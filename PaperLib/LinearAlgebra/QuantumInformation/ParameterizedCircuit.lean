module

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.QAOA
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Parameterized Quantum Circuits, Causal Light Cones, and Gradient Bounds

This module formalizes parameterized quantum circuits on `QubitSpace m`, causal qubit support
and commuting-block Heisenberg light cones, causal invariance of local observable expectations,
exact parameter derivatives, and light-cone gradient bounds:

1. **Controlled-$Z$ gates and one-parameter Pauli rotations** (`GatesAndRotations`):
   `QuantumInformation.czOp`, `QuantumInformation.czLinearIsometryEquiv`,
   `QuantumInformation.pauliRotOp`, `QuantumInformation.pauliRotLinearIsometryEquiv`, and
   `QuantumInformation.hasDerivAt_pauliRotOp`.
2. **Causal qubit support and commuting-block Heisenberg reduction** (`CausalSupportAndBlocks`):
   `QuantumInformation.HasQubitSupport`, `QuantumInformation.commute_of_hasQubitSupport_disjoint`,
   `QuantumInformation.conj_eq_of_hasQubitSupport_disjoint`,
   `QuantumInformation.SupportedUnitary`, `QuantumInformation.blockUnitary`,
   `QuantumInformation.blockActiveSupp`, and
   `QuantumInformation.conj_blockUnitary_eq_filter_and_hasQubitSupport`.
3. **Layered parameterized circuits, light cones, and parameter gradients**
   (`ParameterizedCircuitsAndGradients`):
   `QuantumInformation.ParamGate`, `QuantumInformation.CircuitBlock`,
   `QuantumInformation.paramCircuitUnitary`, `QuantumInformation.circuitObsExpectation`,
   `QuantumInformation.circuitBackwardQubits`, `QuantumInformation.circuitPastLightCone`,
   `QuantumInformation.circuitFutureLightCone`, `QuantumInformation.paramCircuitDerivVec`,
   causal restriction invariance, continuity, exact partial derivatives, light-cone vanishing,
   and uniform `2 * count` gradient bounds.

## Main declarations

- `QuantumInformation.czOp`, `QuantumInformation.czLinearIsometryEquiv`,
  `QuantumInformation.pauliRotOp`, `QuantumInformation.pauliRotLinearIsometryEquiv`,
  `QuantumInformation.hasDerivAt_pauliRotOp`.
- `QuantumInformation.HasQubitSupport`, `QuantumInformation.commute_of_hasQubitSupport_disjoint`,
  `QuantumInformation.conj_eq_of_hasQubitSupport_disjoint`,
  `QuantumInformation.SupportedUnitary`, `QuantumInformation.blockUnitary`,
  `QuantumInformation.blockActiveSupp`,
  `QuantumInformation.conj_blockUnitary_eq_filter_and_hasQubitSupport`.
- `QuantumInformation.ParamGate`, `QuantumInformation.CircuitBlock`,
  `QuantumInformation.paramCircuitUnitary`, `QuantumInformation.circuitObsExpectation`,
  `QuantumInformation.circuitBackwardQubits`, `QuantumInformation.circuitPastLightCone`,
  `QuantumInformation.circuitFutureLightCone`, `QuantumInformation.paramCircuitDerivVec`,
  `QuantumInformation.mem_circuitFutureLightCone_iff`,
  `QuantumInformation.circuitObsExpectation_eq_of_eqOn_pastLightCone`,
  `QuantumInformation.continuous_paramCircuitUnitary`,
  `QuantumInformation.continuous_paramCircuitDerivVec`,
  `QuantumInformation.hasDerivAt_circuitObsExpectation`,
  `QuantumInformation.deriv_circuitObsExpectation_eq`,
  `QuantumInformation.continuous_deriv_circuitObsExpectation`,
  `QuantumInformation.differentiableAt_circuitObsExpectation`,
  `QuantumInformation.abs_deriv_circuitObsExpectation_le`,
  `QuantumInformation.deriv_circuitObsExpectation_eq_zero_of_notMem`,
  `QuantumInformation.deriv_circuitObsExpectation_eq_of_notMem_futureLightCone`.

## References

* Yuqi Huang, Vincent Y. F Tan, Sharu Theresa Jose, *Quantum-Enhanced Neural Contextual Bandit
  Algorithms*, arXiv:2601.02870 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators InnerProductSpace

namespace QuantumInformation

section GatesAndRotations

private lemma norm_of_inner_eq {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →ₗ[ℂ] H} (hT : ∀ ψ φ, ⟪T ψ, T φ⟫_ℂ = ⟪ψ, φ⟫_ℂ) (ψ : H) : ‖T ψ‖ = ‖ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hT, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

/-- Two-qubit controlled-$Z$ gate `czOp i j` acting diagonally in the computational basis by
`-1` when `x i = true ∧ x j = true` and `1` otherwise. -/
def czOp {m : ℕ} (i j : Fin m) : QubitSpace m →ₗ[ℂ] QubitSpace m :=
  diagBasisOp (fun x ↦ if x i && x j then -1 else 1)

/-- Definitional expansion of `czOp i j` as a diagonal computational-basis operator. -/
lemma czOp_def {m : ℕ} (i j : Fin m) :
    czOp i j = diagBasisOp (fun x ↦ if x i && x j then -1 else 1) := by rfl

/-- Coordinate evaluation of `czOp i j` on a state vector. -/
@[simp, grind =] lemma czOp_apply {m : ℕ} (i j : Fin m) (ψ : QubitSpace m) (x : Fin m → Bool) :
    (czOp i j ψ).ofLp x = (if x i && x j then (-1 : ℂ) else 1) * ψ.ofLp x := by
  rw [czOp_def, diagBasisOp_apply]; split_ifs <;> simp

/-- Action of `czOp i j` on a computational basis ket `|x⟩`. -/
@[simp, grind =] lemma czOp_ket {m : ℕ} (i j : Fin m) (x : Fin m → Bool) :
    czOp i j (ket x) = (if x i && x j then (-1 : ℂ) else 1) • ket x := by
  rw [czOp_def, diagBasisOp_ket]; split_ifs <;> simp

/-- On identical indices, `czOp i i` reduces to `pauliZOp i`. -/
lemma czOp_self {m : ℕ} (i : Fin m) : czOp i i = pauliZOp i := by
  ext ψ x; cases h : x i <;> simp [h]

/-- Symmetry of controlled-$Z$ in its two qubit indices: `czOp i j = czOp j i`. -/
lemma czOp_symm {m : ℕ} (i j : Fin m) : czOp i j = czOp j i := by
  ext ψ x; simp [Bool.and_comm]

/-- Every controlled-$Z$ operator `czOp i j` is symmetric (Hermitian). -/
lemma isSymmetric_czOp {m : ℕ} (i j : Fin m) : (czOp i j).IsSymmetric :=
  isSymmetric_diagBasisOp _

/-- Every controlled-$Z$ operator is an involution: `czOp i j ∘ₗ czOp i j = LinearMap.id`. -/
@[simp] lemma czOp_comp_self {m : ℕ} (i j : Fin m) : czOp i j ∘ₗ czOp i j = LinearMap.id := by
  ext ψ x; cases h₁ : x i <;> cases h₂ : x j <;> simp [h₁, h₂]

/-- Applying `czOp i j` twice returns the original state. -/
@[simp] lemma czOp_apply_czOp {m : ℕ} (i j : Fin m) (ψ : QubitSpace m) :
    czOp i j (czOp i j ψ) = ψ := DFunLike.congr_fun (czOp_comp_self i j) ψ

/-- Any two controlled-$Z$ operators commute: `czOp a b ∘ₗ czOp c d = czOp c d ∘ₗ czOp a b`. -/
lemma czOp_comm {m : ℕ} (a b c d : Fin m) : czOp a b ∘ₗ czOp c d = czOp c d ∘ₗ czOp a b := by
  ext ψ x; simp only [LinearMap.comp_apply, czOp_apply]; ring

/-- Every controlled-$Z$ operator preserves inner products. -/
lemma inner_czOp {m : ℕ} (i j : Fin m) (ψ φ : QubitSpace m) :
    ⟪czOp i j ψ, czOp i j φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  rw [isSymmetric_czOp i j _ _, czOp_apply_czOp]

/-- Every controlled-$Z$ operator preserves the $\ell^2$ norm. -/
@[simp] lemma norm_czOp {m : ℕ} (i j : Fin m) (ψ : QubitSpace m) : ‖czOp i j ψ‖ = ‖ψ‖ :=
  norm_of_inner_eq (inner_czOp i j) ψ

/-- `czOp i j` preserves and reflects normalized quantum states. -/
lemma isNormalizedState_czOp_iff {m : ℕ} (i j : Fin m) (ψ : QubitSpace m) :
    IsNormalizedState (czOp i j ψ) ↔ IsNormalizedState ψ := by
  simp only [isNormalizedState_iff, norm_czOp]

/-- Controlled-$Z$ bundled as a $\mathbb{C}$-linear isometric equivalence on `QubitSpace m`. -/
noncomputable def czLinearIsometryEquiv {m : ℕ} (i j : Fin m) :
    QubitSpace m ≃ₗᵢ[ℂ] QubitSpace m where
  toLinearEquiv := LinearEquiv.ofInvolutive (czOp i j) (czOp_apply_czOp i j)
  norm_map' := norm_czOp i j

/-- Evaluation of `czLinearIsometryEquiv i j` agrees with `czOp i j`. -/
@[simp, grind =] lemma czLinearIsometryEquiv_apply {m : ℕ} (i j : Fin m) (ψ : QubitSpace m) :
    czLinearIsometryEquiv i j ψ = czOp i j ψ := by rfl

/-- `czLinearIsometryEquiv i j` is self-inverse. -/
@[simp] lemma czLinearIsometryEquiv_symm {m : ℕ} (i j : Fin m) :
    (czLinearIsometryEquiv i j).symm = czLinearIsometryEquiv i j := by rfl

/-- Underlying linear map of `czLinearIsometryEquiv i j`. -/
lemma czLinearIsometryEquiv_toLinearMap {m : ℕ} (i j : Fin m) :
    (czLinearIsometryEquiv i j).toLinearMap = czOp i j := by ext ψ; rfl

/-- One-parameter rotation operator $\exp(-i\theta G) = \cos(\theta)\,\mathrm{id} -
i\sin(\theta)\,G$ generated by a linear operator $G$. -/
noncomputable def pauliRotOp {H : Type*} [AddCommGroup H] [Module ℂ H]
    (G : H →ₗ[ℂ] H) (θ : ℝ) : H →ₗ[ℂ] H :=
  Complex.cos θ • LinearMap.id - (Complex.I * Complex.sin θ) • G

/-- Definitional expansion of `pauliRotOp G θ`. -/
lemma pauliRotOp_def {H : Type*} [AddCommGroup H] [Module ℂ H] (G : H →ₗ[ℂ] H) (θ : ℝ) :
    pauliRotOp G θ = Complex.cos θ • LinearMap.id - (Complex.I * Complex.sin θ) • G := by rfl

/-- Evaluation of `pauliRotOp G θ` on a vector `ψ`. -/
@[simp, grind =] lemma pauliRotOp_apply {H : Type*} [AddCommGroup H] [Module ℂ H]
    (G : H →ₗ[ℂ] H) (θ : ℝ) (ψ : H) :
    pauliRotOp G θ ψ = Complex.cos θ • ψ - (Complex.I * Complex.sin θ) • G ψ := by rfl

/-- At angle `θ = 0`, `pauliRotOp G 0` is the identity operator. -/
@[simp] lemma pauliRotOp_zero {H : Type*} [AddCommGroup H] [Module ℂ H] (G : H →ₗ[ℂ] H) :
    pauliRotOp G 0 = LinearMap.id := by ext ψ; simp

/-- One-parameter group law for `pauliRotOp G` when `G ∘ₗ G = LinearMap.id`. -/
lemma pauliRotOp_add {H : Type*} [AddCommGroup H] [Module ℂ H] {G : H →ₗ[ℂ] H}
    (hinv : G ∘ₗ G = LinearMap.id) (θ₁ θ₂ : ℝ) :
    pauliRotOp G (θ₁ + θ₂) = pauliRotOp G θ₁ ∘ₗ pauliRotOp G θ₂ := by
  ext ψ
  have hGG : G (G ψ) = ψ := DFunLike.congr_fun hinv ψ
  rw [LinearMap.comp_apply, pauliRotOp_apply, pauliRotOp_apply, pauliRotOp_apply,
    map_sub, map_smul, map_smul, hGG]
  simp only [Complex.ofReal_add, Complex.cos_add, Complex.sin_add, smul_sub, smul_smul]
  have hI : Complex.I * Complex.sin ↑θ₁ * (Complex.I * Complex.sin ↑θ₂) =
      -(Complex.sin ↑θ₁ * Complex.sin ↑θ₂) := by
    rw [mul_mul_mul_comm, Complex.I_mul_I, neg_one_mul]
  have hc₁ : Complex.cos ↑θ₁ * Complex.cos ↑θ₂ - Complex.sin ↑θ₁ * Complex.sin ↑θ₂ =
      Complex.cos ↑θ₁ * Complex.cos ↑θ₂ + -(Complex.sin ↑θ₁ * Complex.sin ↑θ₂) := by ring
  have hc₂ : Complex.I * (Complex.sin ↑θ₁ * Complex.cos ↑θ₂ + Complex.cos ↑θ₁ * Complex.sin ↑θ₂) =
      Complex.cos ↑θ₁ * (Complex.I * Complex.sin ↑θ₂) +
        Complex.I * Complex.sin ↑θ₁ * Complex.cos ↑θ₂ := by ring
  rw [hI, hc₁, hc₂, add_smul, add_smul]; abel

/-- Left inverse relation for `pauliRotOp G`: `pauliRotOp G (-θ) ∘ₗ pauliRotOp G θ = id`. -/
@[simp] lemma pauliRotOp_neg_comp_self {H : Type*} [AddCommGroup H] [Module ℂ H] {G : H →ₗ[ℂ] H}
    (hinv : G ∘ₗ G = LinearMap.id) (θ : ℝ) :
    pauliRotOp G (-θ) ∘ₗ pauliRotOp G θ = LinearMap.id := by
  rw [← pauliRotOp_add hinv, neg_add_cancel, pauliRotOp_zero]

/-- Commuting generators yield commuting rotations. -/
lemma pauliRotOp_comm_of_comm {H : Type*} [AddCommGroup H] [Module ℂ H] {G₁ G₂ : H →ₗ[ℂ] H}
    (hcomm : G₁ ∘ₗ G₂ = G₂ ∘ₗ G₁) (θ₁ θ₂ : ℝ) :
    pauliRotOp G₁ θ₁ ∘ₗ pauliRotOp G₂ θ₂ = pauliRotOp G₂ θ₂ ∘ₗ pauliRotOp G₁ θ₁ := by
  ext ψ
  have h12 : G₁ (G₂ ψ) = G₂ (G₁ ψ) := DFunLike.congr_fun hcomm ψ
  simp only [LinearMap.comp_apply, pauliRotOp_apply, map_sub, map_smul, h12, smul_sub, smul_smul]
  rw [mul_comm (Complex.I * Complex.sin ↑θ₁) (Complex.I * Complex.sin ↑θ₂),
    mul_comm (Complex.cos ↑θ₁) (Complex.cos ↑θ₂),
    mul_comm (Complex.cos ↑θ₁) (Complex.I * Complex.sin ↑θ₂),
    mul_comm (Complex.I * Complex.sin ↑θ₁) (Complex.cos ↑θ₂)]
  abel

/-- Adjoint relation for `pauliRotOp G θ` when `G` is symmetric. -/
lemma inner_pauliRotOp_left {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    {G : H →ₗ[ℂ] H} (hsymm : G.IsSymmetric) (θ : ℝ) (ψ φ : H) :
    ⟪pauliRotOp G θ ψ, φ⟫_ℂ = ⟪ψ, pauliRotOp G (-θ) φ⟫_ℂ := by
  have hcos : starRingEnd ℂ (Complex.cos (θ : ℂ)) = Complex.cos (θ : ℂ) := by
    rw [← Complex.ofReal_cos, Complex.conj_ofReal]
  have hsin : starRingEnd ℂ (Complex.sin (θ : ℂ)) = Complex.sin (θ : ℂ) := by
    rw [← Complex.ofReal_sin, Complex.conj_ofReal]
  simp only [pauliRotOp_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, map_mul, Complex.conj_I, hcos, hsin,
    hsymm ψ φ]
  ring

/-- Every rotation `pauliRotOp G θ` generated by a symmetric involutive `G` preserves inner
products. -/
lemma inner_pauliRotOp {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    {G : H →ₗ[ℂ] H} (hsymm : G.IsSymmetric) (hinv : G ∘ₗ G = LinearMap.id) (θ : ℝ) (ψ φ : H) :
    ⟪pauliRotOp G θ ψ, pauliRotOp G θ φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  rw [inner_pauliRotOp_left hsymm, ← LinearMap.comp_apply, pauliRotOp_neg_comp_self hinv,
    LinearMap.id_apply]

/-- Every rotation `pauliRotOp G θ` generated by a symmetric involutive `G` preserves norms. -/
lemma norm_pauliRotOp {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    {G : H →ₗ[ℂ] H} (hsymm : G.IsSymmetric) (hinv : G ∘ₗ G = LinearMap.id) (θ : ℝ) (ψ : H) :
    ‖pauliRotOp G θ ψ‖ = ‖ψ‖ := norm_of_inner_eq (inner_pauliRotOp hsymm hinv θ) ψ

/-- `pauliRotOp G θ` preserves and reflects normalized quantum states. -/
lemma isNormalizedState_pauliRotOp_iff {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] {G : H →ₗ[ℂ] H} (hsymm : G.IsSymmetric)
    (hinv : G ∘ₗ G = LinearMap.id) (θ : ℝ) (ψ : H) :
    IsNormalizedState (pauliRotOp G θ ψ) ↔ IsNormalizedState ψ := by
  simp only [isNormalizedState_iff, norm_pauliRotOp hsymm hinv]

/-- `pauliRotOp G θ` bundled as a $\mathbb{C}$-linear isometric equivalence with inverse
`pauliRotOp G (-θ)`. -/
noncomputable def pauliRotLinearIsometryEquiv {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (G : H →ₗ[ℂ] H) (hsymm : G.IsSymmetric)
    (hinv : G ∘ₗ G = LinearMap.id) (θ : ℝ) : H ≃ₗᵢ[ℂ] H where
  toLinearEquiv := LinearEquiv.ofLinearMap (pauliRotOp G θ) (pauliRotOp G (-θ))
    (by rw [← pauliRotOp_add hinv, add_neg_cancel, pauliRotOp_zero])
    (pauliRotOp_neg_comp_self hinv θ)
  norm_map' := norm_pauliRotOp hsymm hinv θ

/-- Evaluation of `pauliRotLinearIsometryEquiv` agrees with `pauliRotOp`. -/
@[simp, grind =] lemma pauliRotLinearIsometryEquiv_apply {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (G : H →ₗ[ℂ] H) (hsymm : G.IsSymmetric)
    (hinv : G ∘ₗ G = LinearMap.id) (θ : ℝ) (ψ : H) :
    pauliRotLinearIsometryEquiv G hsymm hinv θ ψ = pauliRotOp G θ ψ := by rfl

/-- The inverse of `pauliRotLinearIsometryEquiv G ... θ` is at angle `-θ`. -/
@[simp] lemma pauliRotLinearIsometryEquiv_symm {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (G : H →ₗ[ℂ] H) (hsymm : G.IsSymmetric)
    (hinv : G ∘ₗ G = LinearMap.id) (θ : ℝ) :
    (pauliRotLinearIsometryEquiv G hsymm hinv θ).symm =
      pauliRotLinearIsometryEquiv G hsymm hinv (-θ) := by ext ψ; rfl

/-- Underlying linear map of `pauliRotLinearIsometryEquiv G ... θ`. -/
lemma pauliRotLinearIsometryEquiv_toLinearMap {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (G : H →ₗ[ℂ] H) (hsymm : G.IsSymmetric)
    (hinv : G ∘ₗ G = LinearMap.id) (θ : ℝ) :
    (pauliRotLinearIsometryEquiv G hsymm hinv θ).toLinearMap = pauliRotOp G θ := by ext ψ; rfl

/-- Compatibility between `pauliRotOp (pauliXOp q) θ` and `pauliXRotOp θ q`. -/
lemma pauliRotOp_pauliXOp_eq_pauliXRotOp {m : ℕ} (q : Fin m) (θ : ℝ) :
    pauliRotOp (pauliXOp q) θ = pauliXRotOp θ q := by
  ext ψ x; simp [pauliRotOp_apply, pauliXRotOp_apply]

/-- Exact derivative of `θ ↦ pauliRotOp G θ ψ` at any angle `θ₀ : ℝ` when
`G ∘ₗ G = LinearMap.id`. -/
theorem hasDerivAt_pauliRotOp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {G : H →ₗ[ℂ] H} (hinv : G ∘ₗ G = LinearMap.id) (ψ : H) (θ₀ : ℝ) :
    HasDerivAt (fun θ : ℝ ↦ pauliRotOp G θ ψ) (-Complex.I • G (pauliRotOp G θ₀ ψ)) θ₀ := by
  have hcos := (Complex.hasDerivAt_cos (θ₀ : ℂ)).comp_ofReal
  have hsin := ((Complex.hasDerivAt_sin (θ₀ : ℂ)).comp_ofReal).const_mul Complex.I
  have hGG : G (G ψ) = ψ := DFunLike.congr_fun hinv ψ
  convert (hcos.smul_const ψ).sub (hsin.smul_const (G ψ)) using 1
  · ext θ; rfl
  · simp only [pauliRotOp_apply, map_sub, map_smul, hGG, smul_sub, smul_smul]
    have hI : (-Complex.I) * (Complex.I * Complex.sin ↑θ₀) = Complex.sin ↑θ₀ := by
      rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    rw [hI, neg_mul, neg_smul, neg_smul]; abel

end GatesAndRotations

section CausalSupportAndBlocks

private def restrictBit {m : ℕ} (S : Finset (Fin m)) (x z : Fin m → Bool) : Fin m → Bool :=
  fun q ↦ if q ∈ S then x q else z q

private lemma restrictBit_notMem {m : ℕ} {S : Finset (Fin m)} (x z : Fin m → Bool) {q : Fin m}
    (hq : q ∉ S) : restrictBit S x z q = z q := by simp [restrictBit, hq]

private lemma restrictBit_subset {m : ℕ} {S T : Finset (Fin m)} (hST : S ⊆ T) (x z : Fin m → Bool) :
    restrictBit S (restrictBit T x z) z = restrictBit S x z := by
  funext q; by_cases hq : q ∈ S <;> simp [restrictBit, hq, fun h ↦ hST h]

private lemma qubitSpace_eq_sum_ket {m : ℕ} (ψ : QubitSpace m) :
    ψ = ∑ y : Fin m → Bool, ψ.ofLp y • ket y := by ext x; simp [ket_apply]

private lemma linearMap_apply_ofLp {m : ℕ} (A : QubitSpace m →ₗ[ℂ] QubitSpace m)
    (ψ : QubitSpace m) (x : Fin m → Bool) :
    (A ψ).ofLp x = ∑ y : Fin m → Bool, ψ.ofLp y * (A (ket y)).ofLp x := by
  conv_lhs => rw [qubitSpace_eq_sum_ket ψ, map_sum]
  simp [Finset.sum_apply]

private lemma linearMap_eq_of_ket {m : ℕ} {A B : QubitSpace m →ₗ[ℂ] QubitSpace m}
    (h : ∀ x y : Fin m → Bool, (A (ket y)).ofLp x = (B (ket y)).ofLp x) : A = B := by
  ext ψ x; rw [linearMap_apply_ofLp A, linearMap_apply_ofLp B]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [h x y]

/-- Qubit causal support predicate: a linear operator `A` on `QubitSpace m` is supported on
`S : Finset (Fin m)` if it acts diagonally as the identity outside `S` and its matrix elements
depend only on coordinates inside `S`. -/
def HasQubitSupport {m : ℕ} (S : Finset (Fin m)) (A : QubitSpace m →ₗ[ℂ] QubitSpace m) : Prop :=
  (∀ x y : Fin m → Bool, (∃ q ∉ S, x q ≠ y q) → (A (ket y)).ofLp x = 0) ∧
  (∀ x y z : Fin m → Bool, (∀ q ∉ S, x q = y q) →
    (A (ket y)).ofLp x =
      (A (ket (fun q ↦ if q ∈ S then y q else z q))).ofLp
        (fun q ↦ if q ∈ S then x q else z q))

/-- Definitional expansion of `HasQubitSupport`. -/
lemma hasQubitSupport_def {m : ℕ} (S : Finset (Fin m)) (A : QubitSpace m →ₗ[ℂ] QubitSpace m) :
    HasQubitSupport S A ↔
      (∀ x y : Fin m → Bool, (∃ q ∉ S, x q ≠ y q) → (A (ket y)).ofLp x = 0) ∧
      (∀ x y z : Fin m → Bool, (∀ q ∉ S, x q = y q) →
        (A (ket y)).ofLp x =
          (A (ket (fun q ↦ if q ∈ S then y q else z q))).ofLp
            (fun q ↦ if q ∈ S then x q else z q)) := by rfl

/-- Unfolding characterization of `HasQubitSupport`. -/
@[simp, grind =] lemma hasQubitSupport_iff {m : ℕ} (S : Finset (Fin m))
    (A : QubitSpace m →ₗ[ℂ] QubitSpace m) :
    HasQubitSupport S A ↔
      (∀ x y : Fin m → Bool, (∃ q ∉ S, x q ≠ y q) → (A (ket y)).ofLp x = 0) ∧
      (∀ x y z : Fin m → Bool, (∀ q ∉ S, x q = y q) →
        (A (ket y)).ofLp x =
          (A (ket (fun q ↦ if q ∈ S then y q else z q))).ofLp
            (fun q ↦ if q ∈ S then x q else z q)) := by rfl

/-- The identity operator is supported on any qubit subset `S`. -/
lemma hasQubitSupport_id {m : ℕ} (S : Finset (Fin m)) :
    HasQubitSupport S (LinearMap.id : QubitSpace m →ₗ[ℂ] QubitSpace m) := by
  refine ⟨fun x y ⟨q, _, hne⟩ ↦ by
    simp [ket_apply, show x ≠ y from fun h ↦ hne (congrFun h q)], fun x y z hxy ↦ ?_⟩
  have heq : x = y ↔ (fun q ↦ if q ∈ S then x q else z q) =
      (fun q ↦ if q ∈ S then y q else z q) := by
    refine ⟨fun h ↦ by subst h; rfl, fun h ↦ funext fun q ↦ ?_⟩
    by_cases hq : q ∈ S
    · simpa [hq] using congrFun h q
    · exact hxy q hq
  simp [ket_apply, heq]

/-- The zero operator is supported on any qubit subset `S`. -/
lemma hasQubitSupport_zero {m : ℕ} (S : Finset (Fin m)) :
    HasQubitSupport S (0 : QubitSpace m →ₗ[ℂ] QubitSpace m) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

/-- Monotonicity of causal support: enlarging `S` preserves `HasQubitSupport`. -/
lemma hasQubitSupport_mono {m : ℕ} {S T : Finset (Fin m)} (hST : S ⊆ T)
    {A : QubitSpace m →ₗ[ℂ] QubitSpace m} (hA : HasQubitSupport S A) : HasQubitSupport T A := by
  refine ⟨fun x y ⟨q, hqT, hne⟩ ↦ hA.1 x y ⟨q, fun hqS ↦ hqT (hST hqS), hne⟩,
    fun x y z hxy ↦ ?_⟩
  change (A (ket y)).ofLp x = (A (ket (restrictBit T y z))).ofLp (restrictBit T x z)
  by_cases hS : ∀ q ∉ S, x q = y q
  · have hS' : ∀ q ∉ S, restrictBit T x z q = restrictBit T y z q := fun q hqS ↦ by
      by_cases hqT : q ∈ T
      · simp [restrictBit, hqT, hS q hqS]
      · simp [restrictBit, hqT]
    have hl := hA.2 x y z hS
    have hr := hA.2 (restrictBit T x z) (restrictBit T y z) z hS'
    change (A (ket y)).ofLp x = (A (ket (restrictBit S y z))).ofLp (restrictBit S x z) at hl
    change (A (ket (restrictBit T y z))).ofLp (restrictBit T x z) =
      (A (ket (restrictBit S (restrictBit T y z) z))).ofLp
        (restrictBit S (restrictBit T x z) z) at hr
    rw [hl, hr, restrictBit_subset hST y z, restrictBit_subset hST x z]
  · push Not at hS
    obtain ⟨q, hqS, hne⟩ := hS
    have hqT : q ∈ T := by by_contra hqT; exact hne (hxy q hqT)
    rw [hA.1 x y ⟨q, hqS, hne⟩, hA.1 (restrictBit T x z) (restrictBit T y z)
      ⟨q, hqS, by simpa [restrictBit, hqT] using hne⟩]

/-- Addition of operators supported on `S` is supported on `S`. -/
lemma hasQubitSupport_add {m : ℕ} {S : Finset (Fin m)} {A B : QubitSpace m →ₗ[ℂ] QubitSpace m}
    (hA : HasQubitSupport S A) (hB : HasQubitSupport S B) : HasQubitSupport S (A + B) :=
  ⟨fun x y h ↦ by simp [hA.1 x y h, hB.1 x y h],
    fun x y z hxy ↦ by simp [hA.2 x y z hxy, hB.2 x y z hxy]⟩

/-- Subtraction of operators supported on `S` is supported on `S`. -/
lemma hasQubitSupport_sub {m : ℕ} {S : Finset (Fin m)} {A B : QubitSpace m →ₗ[ℂ] QubitSpace m}
    (hA : HasQubitSupport S A) (hB : HasQubitSupport S B) : HasQubitSupport S (A - B) :=
  ⟨fun x y h ↦ by simp [hA.1 x y h, hB.1 x y h],
    fun x y z hxy ↦ by simp [hA.2 x y z hxy, hB.2 x y z hxy]⟩

/-- Scalar multiplication preserves `HasQubitSupport S`. -/
lemma hasQubitSupport_smul {m : ℕ} {S : Finset (Fin m)} (c : ℂ)
    {A : QubitSpace m →ₗ[ℂ] QubitSpace m} (hA : HasQubitSupport S A) : HasQubitSupport S (c • A) :=
  ⟨fun x y h ↦ by simp [hA.1 x y h], fun x y z hxy ↦ by simp [hA.2 x y z hxy]⟩

/-- Composition of operators supported on `S` is supported on `S`. -/
lemma hasQubitSupport_comp {m : ℕ} {S : Finset (Fin m)} {A B : QubitSpace m →ₗ[ℂ] QubitSpace m}
    (hA : HasQubitSupport S A) (hB : HasQubitSupport S B) : HasQubitSupport S (A ∘ₗ B) := by
  refine ⟨fun x y ⟨q, hqS, hxy⟩ ↦ ?_, fun x y z hxy ↦ ?_⟩
  · rw [LinearMap.comp_apply, linearMap_apply_ofLp A]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hwy : w q = y q
    · rw [hA.1 x w ⟨q, hqS, hwy.symm ▸ hxy⟩, mul_zero]
    · rw [hB.1 w y ⟨q, hqS, hwy⟩, zero_mul]
  · let τFun : (Fin m → Bool) → (Fin m → Bool) := fun w q ↦
      if q ∈ S then w q else xor (w q) (xor (y q) (z q))
    have hτInv : Function.Involutive τFun := fun w ↦ funext fun q ↦ by
      by_cases hq : q ∈ S <;> simp [τFun, hq]
    let τ : Equiv.Perm (Fin m → Bool) := hτInv.toPerm
    have hτ_apply : ∀ w, τ w = τFun w := fun _ ↦ rfl
    change (A (B (ket y))).ofLp x = (A (B (ket (restrictBit S y z)))).ofLp (restrictBit S x z)
    rw [linearMap_apply_ofLp A (B (ket y)) x,
      linearMap_apply_ofLp A (B (ket (restrictBit S y z)))]
    refine Fintype.sum_equiv τ _ _ fun w ↦ ?_
    by_cases hw : ∀ q ∉ S, w q = y q
    · have hτw : τ w = restrictBit S w z := funext fun q ↦ by
        by_cases hq : q ∈ S
        · simp [hτ_apply, τFun, restrictBit, hq]
        · simp [hτ_apply, τFun, restrictBit, hq, hw q hq]
      rw [hB.2 w y z hw, hA.2 x w z fun q hq ↦ (hxy q hq).trans (hw q hq).symm]
      change (B (ket (restrictBit S y z))).ofLp (restrictBit S w z) *
          (A (ket (restrictBit S w z))).ofLp (restrictBit S x z) =
        (B (ket (restrictBit S y z))).ofLp (τ w) * (A (ket (τ w))).ofLp (restrictBit S x z)
      rw [← hτw]
    · push Not at hw
      obtain ⟨q, hqS, hwy⟩ := hw
      have hτwy : (τ w) q ≠ restrictBit S y z q := by
        simp only [hτ_apply, τFun, hqS, ↓reduceIte, restrictBit]
        cases h1 : w q <;> cases h2 : y q <;> cases h3 : z q <;> simp_all
      rw [hB.1 w y ⟨q, hqS, hwy⟩, hB.1 (τ w) (restrictBit S y z) ⟨q, hqS, hτwy⟩, zero_mul,
        zero_mul]

/-- If `B` is the Hilbert-space adjoint of `A` (`⟪A ψ, φ⟫_ℂ = ⟪ψ, B φ⟫_ℂ`), then
`HasQubitSupport S A` implies `HasQubitSupport S B`. -/
lemma hasQubitSupport_of_inner_eq {m : ℕ} {S : Finset (Fin m)}
    {A B : QubitSpace m →ₗ[ℂ] QubitSpace m} (hinner : ∀ ψ φ, ⟪A ψ, φ⟫_ℂ = ⟪ψ, B φ⟫_ℂ)
    (hA : HasQubitSupport S A) : HasQubitSupport S B := by
  have hmat : ∀ x y : Fin m → Bool, (B (ket y)).ofLp x = starRingEnd ℂ ((A (ket x)).ofLp y) :=
    fun x y ↦ by rw [← inner_ket_left x, ← hinner, ← inner_conj_symm, inner_ket_left]
  refine ⟨fun x y ⟨q, hqS, hxy⟩ ↦ by rw [hmat x y, hA.1 y x ⟨q, hqS, hxy.symm⟩, map_zero],
    fun x y z hxy ↦ by rw [hmat x y, hmat, hA.2 y x z fun q hq ↦ (hxy q hq).symm]⟩

/-- Adjoint preservation of causal support: `HasQubitSupport S (LinearMap.adjoint A)`. -/
lemma hasQubitSupport_adjoint {m : ℕ} {S : Finset (Fin m)} {A : QubitSpace m →ₗ[ℂ] QubitSpace m}
    (hA : HasQubitSupport S A) : HasQubitSupport S (LinearMap.adjoint A) :=
  hasQubitSupport_of_inner_eq (fun ψ φ ↦ (LinearMap.adjoint_inner_right A ψ φ).symm) hA

/-- Inverse of a linear isometric equivalence supported on `S` is also supported on `S`. -/
lemma hasQubitSupport_linearIsometryEquiv_symm {m : ℕ} {S : Finset (Fin m)}
    {U : QubitSpace m ≃ₗᵢ[ℂ] QubitSpace m} (hU : HasQubitSupport S U.toLinearMap) :
    HasQubitSupport S U.symm.toLinearMap :=
  hasQubitSupport_of_inner_eq (fun ψ φ ↦ by
    calc ⟪U.toLinearMap ψ, φ⟫_ℂ = ⟪U ψ, U (U.symm φ)⟫_ℂ := by simp
      _ = ⟪ψ, U.symm.toLinearMap φ⟫_ℂ := U.inner_map_map ψ (U.symm φ)) hU

/-- A diagonal computational-basis operator whose potential depends only on coordinates in `S` is
supported on `S`. -/
lemma hasQubitSupport_diagBasisOp {m : ℕ} {S : Finset (Fin m)} {f : (Fin m → Bool) → ℝ}
    (hf : ∀ x y : Fin m → Bool, (∀ q ∈ S, x q = y q) → f x = f y) :
    HasQubitSupport S (diagBasisOp f) := by
  refine ⟨fun x y ⟨q, _, hxy⟩ ↦ by
    simp [diagBasisOp_ket, ket_apply, show x ≠ y from fun h ↦ hxy (congrFun h q)],
    fun x y z hxy ↦ ?_⟩
  have heq : x = y ↔ restrictBit S x z = restrictBit S y z := by
    refine ⟨fun h ↦ by subst h; rfl, fun h ↦ funext fun q ↦ ?_⟩
    by_cases hq : q ∈ S
    · simpa [restrictBit, hq] using congrFun h q
    · exact hxy q hq
  have hf_eq : f y = f (restrictBit S y z) := hf y _ fun q hq ↦ by simp [restrictBit, hq]
  change (diagBasisOp f (ket y)).ofLp x =
    (diagBasisOp f (ket (restrictBit S y z))).ofLp (restrictBit S x z)
  simp [diagBasisOp_ket, ket_apply, heq, hf_eq]

private lemma eq_bitFlip_iff_restrictBit {m : ℕ} (q : Fin m) (x y z : Fin m → Bool)
    (hxy : ∀ r ∉ ({q} : Finset (Fin m)), x r = y r) :
    x = bitFlip q y ↔ restrictBit {q} x z = bitFlip q (restrictBit {q} y z) := by
  refine ⟨fun h ↦ funext fun r ↦ ?_, fun h ↦ funext fun r ↦ ?_⟩ <;> by_cases hr : r = q
  · subst hr; simp [restrictBit, bitFlip_same, h]
  · simp [restrictBit, hr, bitFlip_ne _ hr]
  · subst hr; simpa [restrictBit, bitFlip_same] using congrFun h r
  · rw [bitFlip_ne _ hr]; exact hxy r (by simpa using hr)

/-- `pauliXOp q` is supported on `{q}`. -/
lemma hasQubitSupport_pauliXOp {m : ℕ} (q : Fin m) : HasQubitSupport {q} (pauliXOp q) := by
  refine ⟨fun x y ⟨r, hr, hxy⟩ ↦ ?_, fun x y z hxy ↦ ?_⟩
  · have hr' : r ≠ q := by simpa using hr
    simp [pauliXOp_ket, ket_apply,
      show x ≠ bitFlip q y from fun h ↦ hxy (by rw [h, bitFlip_ne y hr'])]
  · change (pauliXOp q (ket y)).ofLp x =
      (pauliXOp q (ket (restrictBit {q} y z))).ofLp (restrictBit {q} x z)
    simp [pauliXOp_ket, ket_apply, eq_bitFlip_iff_restrictBit q x y z hxy]

/-- `pauliYOp q` is supported on `{q}`. -/
lemma hasQubitSupport_pauliYOp {m : ℕ} (q : Fin m) : HasQubitSupport {q} (pauliYOp q) := by
  refine ⟨fun x y ⟨r, hr, hxy⟩ ↦ ?_, fun x y z hxy ↦ ?_⟩
  · have hr' : r ≠ q := by simpa using hr
    simp [pauliYOp_ket, ket_apply,
      show x ≠ bitFlip q y from fun h ↦ hxy (by rw [h, bitFlip_ne y hr'])]
  · change (pauliYOp q (ket y)).ofLp x =
      (pauliYOp q (ket (restrictBit {q} y z))).ofLp (restrictBit {q} x z)
    simp [pauliYOp_ket, ket_apply, restrictBit, eq_bitFlip_iff_restrictBit q x y z hxy]

/-- `pauliZOp q` is supported on `{q}`. -/
lemma hasQubitSupport_pauliZOp {m : ℕ} (q : Fin m) : HasQubitSupport {q} (pauliZOp q) :=
  hasQubitSupport_diagBasisOp fun _ _ h ↦ by rw [h q (Finset.mem_singleton_self q)]

/-- A rotation `pauliRotOp G θ` inherits the qubit support of its generator `G`. -/
lemma hasQubitSupport_pauliRotOp {m : ℕ} {S : Finset (Fin m)}
    {G : QubitSpace m →ₗ[ℂ] QubitSpace m} (hG : HasQubitSupport S G) (θ : ℝ) :
    HasQubitSupport S (pauliRotOp G θ) := by
  rw [pauliRotOp_def]; exact hasQubitSupport_sub (hasQubitSupport_smul _ (hasQubitSupport_id S))
    (hasQubitSupport_smul _ hG)

/-- `pauliXRotOp θ q` is supported on `{q}`. -/
lemma hasQubitSupport_pauliXRotOp {m : ℕ} (θ : ℝ) (q : Fin m) :
    HasQubitSupport {q} (pauliXRotOp θ q) := by
  rw [← pauliRotOp_pauliXOp_eq_pauliXRotOp]
  exact hasQubitSupport_pauliRotOp (hasQubitSupport_pauliXOp q) θ

/-- Controlled-$Z$ `czOp i j` is supported on `{i, j}`. -/
lemma hasQubitSupport_czOp {m : ℕ} (i j : Fin m) : HasQubitSupport {i, j} (czOp i j) := by
  rw [czOp_def]
  exact hasQubitSupport_diagBasisOp fun x y h ↦ by
    rw [h i (Finset.mem_insert_self i _),
      h j (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))]

/-- **Disjoint commutation**: operators with disjoint causal qubit supports commute. -/
theorem commute_of_hasQubitSupport_disjoint {m : ℕ} {S T : Finset (Fin m)}
    {A B : QubitSpace m →ₗ[ℂ] QubitSpace m} (hA : HasQubitSupport S A) (hB : HasQubitSupport T B)
    (hST : Disjoint S T) : A ∘ₗ B = B ∘ₗ A := by
  refine linearMap_eq_of_ket fun x y ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, linearMap_apply_ofLp A, linearMap_apply_ofLp B]
  by_cases hfar : ∃ q, q ∉ S ∧ q ∉ T ∧ x q ≠ y q
  · obtain ⟨q, hqS, hqT, hxy⟩ := hfar
    have zero_sum {U V : QubitSpace m →ₗ[ℂ] QubitSpace m} {SU SV : Finset (Fin m)}
        (hU : HasQubitSupport SU U) (hV : HasQubitSupport SV V) (hqU : q ∉ SU) (hqV : q ∉ SV) :
        ∑ w : Fin m → Bool, (V (ket y)).ofLp w * (U (ket w)).ofLp x = 0 :=
      Finset.sum_eq_zero fun w _ ↦ by
        by_cases hwy : w q = y q
        · rw [hU.1 x w ⟨q, hqU, hwy.symm ▸ hxy⟩, mul_zero]
        · rw [hV.1 w y ⟨q, hqV, hwy⟩, zero_mul]
    rw [zero_sum hA hB hqS hqT, zero_sum hB hA hqT hqS]
  · push Not at hfar
    let w₁ := restrictBit T x y
    let w₂ := restrictBit S x y
    have single_sum {U V : QubitSpace m →ₗ[ℂ] QubitSpace m} {SU SV : Finset (Fin m)}
        (hU : HasQubitSupport SU U) (hV : HasQubitSupport SV V) (hd : Disjoint SU SV) :
        ∑ w : Fin m → Bool, (V (ket y)).ofLp w * (U (ket w)).ofLp x =
          (V (ket y)).ofLp (restrictBit SV x y) * (U (ket (restrictBit SV x y))).ofLp x := by
      refine Finset.sum_eq_single _ (fun w _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
      obtain ⟨q, hq⟩ := Function.ne_iff.mp hne
      by_cases hqV : q ∈ SV
      · rw [hU.1 x w ⟨q, Finset.disjoint_right.mp hd hqV,
          by simpa [restrictBit, hqV] using hq.symm⟩, mul_zero]
      · rw [hV.1 w y ⟨q, hqV, by simpa [restrictBit, hqV] using hq⟩, zero_mul]
    have hL := single_sum hA hB hST
    have hR := single_sum hB hA hST.symm
    have hB_eq : (B (ket y)).ofLp w₁ = (B (ket w₂)).ofLp x := by
      have hTy : restrictBit T y x = w₂ := funext fun q ↦ by
        by_cases hqT : q ∈ T
        · simp [restrictBit, hqT, w₂, Finset.disjoint_right.mp hST hqT]
        · by_cases hqS : q ∈ S
          · simp [restrictBit, hqT, w₂, hqS]
          · simp [restrictBit, hqT, w₂, hqS, hfar q hqS hqT]
      have hTx : restrictBit T w₁ x = x := funext fun q ↦ by
        by_cases hqT : q ∈ T <;> simp [restrictBit, w₁, hqT]
      have hb := hB.2 w₁ y x fun q hqT ↦ restrictBit_notMem x y hqT
      change (B (ket y)).ofLp w₁ = (B (ket (restrictBit T y x))).ofLp (restrictBit T w₁ x) at hb
      rwa [hTy, hTx] at hb
    have hA_eq : (A (ket w₁)).ofLp x = (A (ket y)).ofLp w₂ := by
      have hSw1 : restrictBit S w₁ y = y := funext fun q ↦ by
        by_cases hqS : q ∈ S
        · simp [restrictBit, hqS, w₁, Finset.disjoint_left.mp hST hqS]
        · simp [restrictBit, hqS]
      have ha := hA.2 x w₁ y fun q hqS ↦ by
        by_cases hqT : q ∈ T
        · simp [w₁, restrictBit, hqT]
        · simp [w₁, restrictBit, hqT, hfar q hqS hqT]
      change (A (ket w₁)).ofLp x = (A (ket (restrictBit S w₁ y))).ofLp (restrictBit S x y) at ha
      rwa [hSw1] at ha
    rw [hL, hR, hB_eq, hA_eq, mul_comm]

/-- Heisenberg conjugation by a unitary supported outside `T` fixes observables supported on
`T`. -/
lemma conj_eq_of_hasQubitSupport_disjoint {m : ℕ} {S T : Finset (Fin m)}
    {U : QubitSpace m ≃ₗᵢ[ℂ] QubitSpace m} {O : QubitSpace m →ₗ[ℂ] QubitSpace m}
    (hU : HasQubitSupport S U.toLinearMap) (hO : HasQubitSupport T O) (hST : Disjoint S T) :
    U.symm.toLinearMap ∘ₗ O ∘ₗ U.toLinearMap = O := by
  have hcomm := commute_of_hasQubitSupport_disjoint hU hO hST
  rw [← hcomm, ← LinearMap.comp_assoc]; ext ψ; simp

/-- A unitary gate bundled with its causal qubit support `supp`. -/
structure SupportedUnitary (m : ℕ) where
  /-- Underlying unitary operator on `QubitSpace m`. -/
  unitary : QubitSpace m ≃ₗᵢ[ℂ] QubitSpace m
  /-- Qubit subset supporting `unitary`. -/
  supp : Finset (Fin m)
  /-- Proof that `unitary` is supported on `supp`. -/
  hasQubitSupport : HasQubitSupport supp unitary.toLinearMap

/-- Sequential unitary composition of a list of `SupportedUnitary` gates. -/
noncomputable def blockUnitary {m : ℕ} :
    List (SupportedUnitary m) → (QubitSpace m ≃ₗᵢ[ℂ] QubitSpace m)
  | [] => LinearIsometryEquiv.refl ℂ (QubitSpace m)
  | g :: gs => g.unitary.trans (blockUnitary gs)

/-- Unitary of the empty gate list is the identity. -/
@[simp, grind =] lemma blockUnitary_nil {m : ℕ} :
    blockUnitary ([] : List (SupportedUnitary m)) =
      LinearIsometryEquiv.refl ℂ (QubitSpace m) := by rfl

/-- Unitary of a cons gate list acts by `g.unitary` followed by `blockUnitary gs`. -/
@[simp, grind =] lemma blockUnitary_cons {m : ℕ} (g : SupportedUnitary m)
    (gs : List (SupportedUnitary m)) :
    blockUnitary (g :: gs) = g.unitary.trans (blockUnitary gs) := by rfl

/-- Active qubit support obtained by merging all gates in `gs` that intersect `S`. -/
def blockActiveSupp {m : ℕ} (gs : List (SupportedUnitary m)) (S : Finset (Fin m)) :
    Finset (Fin m) :=
  S ∪ gs.foldr (fun g acc ↦ if Disjoint g.supp S then acc else g.supp ∪ acc) ∅

/-- Definitional expansion of `blockActiveSupp`. -/
lemma blockActiveSupp_def {m : ℕ} (gs : List (SupportedUnitary m)) (S : Finset (Fin m)) :
    blockActiveSupp gs S =
      S ∪ gs.foldr (fun g acc ↦ if Disjoint g.supp S then acc else g.supp ∪ acc) ∅ := by rfl

/-- Membership characterization of `blockActiveSupp`. -/
@[simp, grind =] lemma mem_blockActiveSupp {m : ℕ} (gs : List (SupportedUnitary m))
    (S : Finset (Fin m)) (q : Fin m) :
    q ∈ blockActiveSupp gs S ↔ q ∈ S ∨ ∃ g ∈ gs, ¬ Disjoint g.supp S ∧ q ∈ g.supp := by
  rw [blockActiveSupp_def, Finset.mem_union]
  refine or_congr_right ?_
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldr_cons, List.mem_cons]
    by_cases hdis : Disjoint g.supp S
    · simp only [hdis, ↓reduceIte, ih]
      exact ⟨fun ⟨g', hg', h⟩ ↦ ⟨g', Or.inr hg', h⟩,
        fun ⟨g', hg', h⟩ ↦ hg'.elim (fun hge ↦ absurd (hge ▸ hdis) h.1) (fun hg' ↦ ⟨g', hg', h⟩)⟩
    · simp only [hdis, ↓reduceIte, Finset.mem_union, ih]
      exact ⟨fun h ↦ h.elim (fun hq ↦ ⟨g, Or.inl rfl, hdis, hq⟩)
          (fun ⟨g', hg', hd, hq⟩ ↦ ⟨g', Or.inr hg', hd, hq⟩),
        fun ⟨g', hg', hd, hq⟩ ↦ hg'.elim (fun hge ↦ Or.inl (hge ▸ hq))
          (fun hg' ↦ Or.inr ⟨g', hg', hd, hq⟩)⟩

/-- Monotonicity of `blockActiveSupp` in the qubit subset `S`. -/
lemma blockActiveSupp_mono {m : ℕ} (gs : List (SupportedUnitary m)) {S T : Finset (Fin m)}
    (hST : S ⊆ T) : blockActiveSupp gs S ⊆ blockActiveSupp gs T := fun q hq ↦ by
  rw [mem_blockActiveSupp] at hq ⊢
  rcases hq with hqS | ⟨g, hg, hnd, hqg⟩
  · exact Or.inl (hST hqS)
  · exact Or.inr ⟨g, hg, fun hdis ↦ hnd (hdis.mono_right hST), hqg⟩

private lemma commute_blockUnitary_of_forall {m : ℕ} {U : QubitSpace m ≃ₗᵢ[ℂ] QubitSpace m}
    {gs : List (SupportedUnitary m)}
    (h : ∀ g ∈ gs, U.toLinearMap ∘ₗ g.unitary.toLinearMap =
      g.unitary.toLinearMap ∘ₗ U.toLinearMap) :
    U.toLinearMap ∘ₗ (blockUnitary gs).toLinearMap =
      (blockUnitary gs).toLinearMap ∘ₗ U.toLinearMap := by
  induction gs with
  | nil => simp [blockUnitary_nil]
  | cons g gs ih =>
    have hcons : (blockUnitary (g :: gs)).toLinearMap =
        (blockUnitary gs).toLinearMap ∘ₗ g.unitary.toLinearMap := rfl
    rw [hcons, ← LinearMap.comp_assoc, ih fun g' hg' ↦ h g' (List.mem_cons_of_mem _ hg'),
      LinearMap.comp_assoc, h g List.mem_cons_self, ← LinearMap.comp_assoc]

private lemma blockUnitary_eq_filter_trans {m : ℕ} (p : SupportedUnitary m → Bool) :
    ∀ (gs : List (SupportedUnitary m)),
      (gs.Pairwise fun a b ↦ a.unitary.toLinearMap ∘ₗ b.unitary.toLinearMap =
        b.unitary.toLinearMap ∘ₗ a.unitary.toLinearMap) →
      (blockUnitary gs).toLinearMap =
        ((blockUnitary (gs.filter p)).trans (blockUnitary (gs.filter (!p ·)))).toLinearMap
  | [], _ => by simp [blockUnitary_nil]
  | g :: gs, hpair => by
    rw [List.pairwise_cons] at hpair
    have hcons : (blockUnitary (g :: gs)).toLinearMap =
        (blockUnitary gs).toLinearMap ∘ₗ g.unitary.toLinearMap := rfl
    have hcomm_p := commute_blockUnitary_of_forall (gs := gs.filter p) fun g' hg' ↦
      hpair.1 g' (List.mem_of_mem_filter hg')
    rw [hcons, blockUnitary_eq_filter_trans p gs hpair.2]
    by_cases hpg : p g = true
    · simp only [List.filter_cons, hpg, ↓reduceIte, Bool.not_true, Bool.false_eq_true]; rfl
    · have hpg' : p g = false := Bool.eq_false_iff.mpr hpg
      simp only [List.filter_cons, hpg', Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      change ((blockUnitary (gs.filter (!p ·))).toLinearMap ∘ₗ
          (blockUnitary (gs.filter p)).toLinearMap) ∘ₗ g.unitary.toLinearMap =
        ((blockUnitary (gs.filter (!p ·))).toLinearMap ∘ₗ g.unitary.toLinearMap) ∘ₗ
          (blockUnitary (gs.filter p)).toLinearMap
      rw [LinearMap.comp_assoc, ← hcomm_p, ← LinearMap.comp_assoc]

private lemma conj_blockUnitary_eq_self_of_disjoint {m : ℕ} {S : Finset (Fin m)}
    {O : QubitSpace m →ₗ[ℂ] QubitSpace m} (hO : HasQubitSupport S O)
    (gs : List (SupportedUnitary m)) (hdis : ∀ g ∈ gs, Disjoint g.supp S) :
    (blockUnitary gs).symm.toLinearMap ∘ₗ O ∘ₗ (blockUnitary gs).toLinearMap = O := by
  induction gs with
  | nil => ext ψ; simp [blockUnitary_nil]
  | cons g gs ih =>
    have hg := conj_eq_of_hasQubitSupport_disjoint g.hasQubitSupport hO (hdis g List.mem_cons_self)
    have ih' := ih fun g' hg' ↦ hdis g' (List.mem_cons_of_mem _ hg')
    have h1 : (blockUnitary (g :: gs)).toLinearMap =
        (blockUnitary gs).toLinearMap ∘ₗ g.unitary.toLinearMap := rfl
    have h2 : (blockUnitary (g :: gs)).symm.toLinearMap =
        g.unitary.symm.toLinearMap ∘ₗ (blockUnitary gs).symm.toLinearMap := rfl
    rw [h1, h2, show (g.unitary.symm.toLinearMap ∘ₗ (blockUnitary gs).symm.toLinearMap) ∘ₗ O ∘ₗ
        ((blockUnitary gs).toLinearMap ∘ₗ g.unitary.toLinearMap) = g.unitary.symm.toLinearMap ∘ₗ
        ((blockUnitary gs).symm.toLinearMap ∘ₗ O ∘ₗ (blockUnitary gs).toLinearMap) ∘ₗ
        g.unitary.toLinearMap by simp only [LinearMap.comp_assoc], ih', hg]

private lemma hasQubitSupport_conj_blockUnitary_of_subset {m : ℕ} {S T : Finset (Fin m)}
    (hST : S ⊆ T) {O : QubitSpace m →ₗ[ℂ] QubitSpace m} (hO : HasQubitSupport S O) :
    ∀ (gs : List (SupportedUnitary m)), (∀ g ∈ gs, g.supp ⊆ T) →
      HasQubitSupport T ((blockUnitary gs).symm.toLinearMap ∘ₗ O ∘ₗ (blockUnitary gs).toLinearMap)
  | [], _ => by simpa [blockUnitary_nil] using hasQubitSupport_mono hST hO
  | g :: gs, hgs => by
    have ih := hasQubitSupport_conj_blockUnitary_of_subset hST hO gs
      fun g' hg' ↦ hgs g' (List.mem_cons_of_mem _ hg')
    have hgU := hasQubitSupport_mono (hgs g List.mem_cons_self) g.hasQubitSupport
    have h1 : (blockUnitary (g :: gs)).toLinearMap =
        (blockUnitary gs).toLinearMap ∘ₗ g.unitary.toLinearMap := rfl
    have h2 : (blockUnitary (g :: gs)).symm.toLinearMap =
        g.unitary.symm.toLinearMap ∘ₗ (blockUnitary gs).symm.toLinearMap := rfl
    rw [h1, h2, show (g.unitary.symm.toLinearMap ∘ₗ (blockUnitary gs).symm.toLinearMap) ∘ₗ O ∘ₗ
        ((blockUnitary gs).toLinearMap ∘ₗ g.unitary.toLinearMap) = g.unitary.symm.toLinearMap ∘ₗ
        (((blockUnitary gs).symm.toLinearMap ∘ₗ O ∘ₗ (blockUnitary gs).toLinearMap) ∘ₗ
        g.unitary.toLinearMap) by simp only [LinearMap.comp_assoc]]
    exact hasQubitSupport_comp (hasQubitSupport_linearIsometryEquiv_symm hgU)
      (hasQubitSupport_comp ih hgU)

/-- **Commuting-block conjugation invariance**: in a pairwise-commuting block `gs`, gates
disjoint from `S` cancel in `U_block† ∘ₗ O ∘ₗ U_block`, leaving an operator supported on
`blockActiveSupp gs S`. -/
theorem conj_blockUnitary_eq_filter_and_hasQubitSupport {m : ℕ} {S : Finset (Fin m)}
    {O : QubitSpace m →ₗ[ℂ] QubitSpace m} (hO : HasQubitSupport S O)
    (gs : List (SupportedUnitary m))
    (hcomm : gs.Pairwise fun a b ↦
      a.unitary.toLinearMap ∘ₗ b.unitary.toLinearMap =
        b.unitary.toLinearMap ∘ₗ a.unitary.toLinearMap) :
    ((blockUnitary gs).symm.toLinearMap ∘ₗ O ∘ₗ (blockUnitary gs).toLinearMap =
        (blockUnitary (gs.filter fun g ↦ decide (¬ Disjoint g.supp S))).symm.toLinearMap ∘ₗ O ∘ₗ
          (blockUnitary (gs.filter fun g ↦ decide (¬ Disjoint g.supp S))).toLinearMap) ∧
      HasQubitSupport (blockActiveSupp gs S)
        ((blockUnitary gs).symm.toLinearMap ∘ₗ O ∘ₗ (blockUnitary gs).toLinearMap) := by
  classical
  let p : SupportedUnitary m → Bool := fun g ↦ decide (¬ Disjoint g.supp S)
  let gsIn := gs.filter p; let gsOut := gs.filter (!p ·)
  have heq_lie : blockUnitary gs = (blockUnitary gsIn).trans (blockUnitary gsOut) :=
    LinearIsometryEquiv.ext fun ψ ↦ DFunLike.congr_fun (blockUnitary_eq_filter_trans p gs hcomm) ψ
  have hsymm_eq : (blockUnitary gs).symm.toLinearMap =
      (blockUnitary gsIn).symm.toLinearMap ∘ₗ (blockUnitary gsOut).symm.toLinearMap := by
    rw [heq_lie]; rfl
  have hfwd_eq : (blockUnitary gs).toLinearMap =
      (blockUnitary gsOut).toLinearMap ∘ₗ (blockUnitary gsIn).toLinearMap := by
    rw [heq_lie]; rfl
  have hcancel := conj_blockUnitary_eq_self_of_disjoint hO gsOut fun g hg ↦ by
    simpa [gsOut, p] using (List.mem_filter.mp hg).2
  have hconj : (blockUnitary gs).symm.toLinearMap ∘ₗ O ∘ₗ (blockUnitary gs).toLinearMap =
      (blockUnitary gsIn).symm.toLinearMap ∘ₗ O ∘ₗ (blockUnitary gsIn).toLinearMap := by
    rw [hsymm_eq, hfwd_eq, show ((blockUnitary gsIn).symm.toLinearMap ∘ₗ
        (blockUnitary gsOut).symm.toLinearMap) ∘ₗ O ∘ₗ ((blockUnitary gsOut).toLinearMap ∘ₗ
        (blockUnitary gsIn).toLinearMap) = (blockUnitary gsIn).symm.toLinearMap ∘ₗ
        ((blockUnitary gsOut).symm.toLinearMap ∘ₗ O ∘ₗ (blockUnitary gsOut).toLinearMap) ∘ₗ
        (blockUnitary gsIn).toLinearMap by simp only [LinearMap.comp_assoc], hcancel]
  refine ⟨hconj, hconj ▸ hasQubitSupport_conj_blockUnitary_of_subset
    (fun q hq ↦ (mem_blockActiveSupp gs S q).mpr (Or.inl hq)) hO gsIn fun g hg q hq ↦ ?_⟩
  have hg' := List.mem_filter.mp hg
  exact (mem_blockActiveSupp gs S q).mpr (Or.inr ⟨g, hg'.1, by simpa [p] using hg'.2, hq⟩)

end CausalSupportAndBlocks

section ParameterizedCircuitsAndGradients

/-- A gate in a parameterized quantum circuit on `m` qubits with `p` real parameters:
either a fixed `SupportedUnitary m` gate or a one-parameter Pauli-type rotation
`pauliRotOp G (θ paramIdx)` generated by a symmetric involutive operator `G` supported on `supp`. -/
inductive ParamGate (m p : ℕ) : Type
  | fixed (gate : SupportedUnitary m) : ParamGate m p
  | rot (paramIdx : Fin p) (gen : QubitSpace m →ₗ[ℂ] QubitSpace m)
      (hsymm : gen.IsSymmetric) (hinv : gen ∘ₗ gen = LinearMap.id)
      (supp : Finset (Fin m)) (hsupp : HasQubitSupport supp gen) : ParamGate m p

/-- Causal qubit support of a `ParamGate m p` (independent of parameter values). -/
def ParamGate.supp {m p : ℕ} : ParamGate m p → Finset (Fin m)
  | .fixed g => g.supp
  | .rot _ _ _ _ supp _ => supp

@[simp, grind =] lemma ParamGate.supp_fixed {m p : ℕ} (g : SupportedUnitary m) :
    (ParamGate.fixed g : ParamGate m p).supp = g.supp := by rfl

@[simp, grind =] lemma ParamGate.supp_rot {m p : ℕ} (i : Fin p)
    (G : QubitSpace m →ₗ[ℂ] QubitSpace m) (hsymm : G.IsSymmetric) (hinv : G ∘ₗ G = LinearMap.id)
    (supp : Finset (Fin m)) (hsupp : HasQubitSupport supp G) :
    (ParamGate.rot i G hsymm hinv supp hsupp).supp = supp := by rfl

/-- Parameter index used by a `ParamGate m p`, if it is a rotation gate. -/
def ParamGate.paramOpt {m p : ℕ} : ParamGate m p → Option (Fin p)
  | .fixed _ => none
  | .rot i _ _ _ _ _ => some i

@[simp, grind =] lemma ParamGate.paramOpt_fixed {m p : ℕ} (g : SupportedUnitary m) :
    (ParamGate.fixed g : ParamGate m p).paramOpt = none := by rfl

@[simp, grind =] lemma ParamGate.paramOpt_rot {m p : ℕ} (i : Fin p)
    (G : QubitSpace m →ₗ[ℂ] QubitSpace m) (hsymm : G.IsSymmetric) (hinv : G ∘ₗ G = LinearMap.id)
    (supp : Finset (Fin m)) (hsupp : HasQubitSupport supp G) :
    (ParamGate.rot i G hsymm hinv supp hsupp).paramOpt = some i := by rfl

/-- Whether a `ParamGate m p` depends on parameter `i : Fin p`. -/
def ParamGate.usesParam {m p : ℕ} (i : Fin p) : ParamGate m p → Bool
  | .fixed _ => false
  | .rot j _ _ _ _ _ => decide (j = i)

@[simp, grind =] lemma ParamGate.usesParam_fixed {m p : ℕ} (i : Fin p) (g : SupportedUnitary m) :
    (ParamGate.fixed g : ParamGate m p).usesParam i = false := by rfl

@[simp, grind =] lemma ParamGate.usesParam_rot {m p : ℕ} (i j : Fin p)
    (G : QubitSpace m →ₗ[ℂ] QubitSpace m) (hsymm : G.IsSymmetric) (hinv : G ∘ₗ G = LinearMap.id)
    (supp : Finset (Fin m)) (hsupp : HasQubitSupport supp G) :
    (ParamGate.rot j G hsymm hinv supp hsupp).usesParam i = decide (j = i) := by rfl

/-- Evaluate a `ParamGate m p` at parameter vector `θ : Fin p → ℝ` as a `SupportedUnitary m`. -/
noncomputable def ParamGate.eval {m p : ℕ} (θ : Fin p → ℝ) : ParamGate m p → SupportedUnitary m
  | .fixed g => g
  | .rot i G hsymm hinv supp hsupp =>
      { unitary := pauliRotLinearIsometryEquiv G hsymm hinv (θ i)
        supp := supp
        hasQubitSupport := hasQubitSupport_pauliRotOp hsupp (θ i) }

@[simp, grind =] lemma ParamGate.eval_supp {m p : ℕ} (θ : Fin p → ℝ) (g : ParamGate m p) :
    (g.eval θ).supp = g.supp := by cases g <;> rfl

/-- Evaluate a `ParamGate m p` as a `ℂ`-linear isometric equivalence on `QubitSpace m`. -/
noncomputable def ParamGate.unitary {m p : ℕ} (g : ParamGate m p) (θ : Fin p → ℝ) :
    QubitSpace m ≃ₗᵢ[ℂ] QubitSpace m :=
  (g.eval θ).unitary

@[simp, grind =] lemma ParamGate.eval_unitary {m p : ℕ} (θ : Fin p → ℝ) (g : ParamGate m p) :
    (g.eval θ).unitary = g.unitary θ := by rfl

@[simp, grind =] lemma ParamGate.unitary_fixed {m p : ℕ} (g : SupportedUnitary m) (θ : Fin p → ℝ) :
    (ParamGate.fixed g : ParamGate m p).unitary θ = g.unitary := by rfl

@[simp, grind =] lemma ParamGate.unitary_rot {m p : ℕ} (i : Fin p)
    (G : QubitSpace m →ₗ[ℂ] QubitSpace m) (hsymm : G.IsSymmetric) (hinv : G ∘ₗ G = LinearMap.id)
    (supp : Finset (Fin m)) (hsupp : HasQubitSupport supp G) (θ : Fin p → ℝ) :
    (ParamGate.rot i G hsymm hinv supp hsupp).unitary θ =
      pauliRotLinearIsometryEquiv G hsymm hinv (θ i) := by rfl

/-- A pairwise-commuting block (layer) of parameterized gates. -/
structure CircuitBlock (m p : ℕ) where
  /-- Ordered list of gates inside this commuting block. -/
  gates : List (ParamGate m p)
  /-- Pairwise commutation holds at all parameter vectors `θ`. -/
  pairwiseComm : ∀ θ : Fin p → ℝ,
    (gates.map (·.eval θ)).Pairwise fun a b ↦
      a.unitary.toLinearMap ∘ₗ b.unitary.toLinearMap =
        b.unitary.toLinearMap ∘ₗ a.unitary.toLinearMap

/-- Sequential unitary composition of a list of `CircuitBlock m p` blocks at parameters `θ`. -/
noncomputable def paramCircuitUnitary {m p : ℕ} :
    List (CircuitBlock m p) → (Fin p → ℝ) → (QubitSpace m ≃ₗᵢ[ℂ] QubitSpace m)
  | [], _ => LinearIsometryEquiv.refl ℂ (QubitSpace m)
  | b :: bs, θ => (blockUnitary (b.gates.map (·.eval θ))).trans (paramCircuitUnitary bs θ)

@[simp, grind =] lemma paramCircuitUnitary_nil {m p : ℕ} (θ : Fin p → ℝ) :
    paramCircuitUnitary ([] : List (CircuitBlock m p)) θ =
      LinearIsometryEquiv.refl ℂ (QubitSpace m) := by rfl

@[simp, grind =] lemma paramCircuitUnitary_cons {m p : ℕ} (b : CircuitBlock m p)
    (bs : List (CircuitBlock m p)) (θ : Fin p → ℝ) :
    paramCircuitUnitary (b :: bs) θ =
      (blockUnitary (b.gates.map (·.eval θ))).trans (paramCircuitUnitary bs θ) := by rfl

/-- Real expectation value $\langle \psi_0 | U(\theta)^\dagger O U(\theta) | \psi_0 \rangle$
of an observable `O` under a parameterized circuit `circuit` applied to initial state `ψ₀`. -/
noncomputable def circuitObsExpectation {m p : ℕ} (ψ₀ : QubitSpace m)
    (circuit : List (CircuitBlock m p)) (O : QubitSpace m →ₗ[ℂ] QubitSpace m)
    (θ : Fin p → ℝ) : ℝ :=
  expectationValue O (paramCircuitUnitary circuit θ ψ₀)

lemma circuitObsExpectation_def {m p : ℕ} (ψ₀ : QubitSpace m)
    (circuit : List (CircuitBlock m p)) (O : QubitSpace m →ₗ[ℂ] QubitSpace m) :
    circuitObsExpectation ψ₀ circuit O = fun θ ↦
      expectationValue O (paramCircuitUnitary circuit θ ψ₀) := by rfl

@[simp, grind =] lemma circuitObsExpectation_apply {m p : ℕ} (ψ₀ : QubitSpace m)
    (circuit : List (CircuitBlock m p)) (O : QubitSpace m →ₗ[ℂ] QubitSpace m)
    (θ : Fin p → ℝ) :
    circuitObsExpectation ψ₀ circuit O θ =
      expectationValue O (paramCircuitUnitary circuit θ ψ₀) := by rfl

lemma abs_circuitObsExpectation_le {m p : ℕ} {ψ₀ : QubitSpace m} (hψ₀ : IsNormalizedState ψ₀)
    (circuit : List (CircuitBlock m p)) {O : QubitSpace m →ₗ[ℂ] QubitSpace m}
    (hO : ∀ ψ : QubitSpace m, ‖O ψ‖ ≤ ‖ψ‖) (θ : Fin p → ℝ) :
    |circuitObsExpectation ψ₀ circuit O θ| ≤ 1 := by
  rw [circuitObsExpectation_apply, expectationValue_apply]
  set φ := paramCircuitUnitary circuit θ ψ₀
  have hφ : ‖φ‖ = 1 := by simpa [φ] using hψ₀.norm_eq_one
  calc |(⟪φ, O φ⟫_ℂ).re|
      ≤ ‖⟪φ, O φ⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖φ‖ * ‖O φ‖ := norm_inner_le_norm _ _
    _ ≤ ‖φ‖ * ‖φ‖ := mul_le_mul_of_nonneg_left (hO φ) (norm_nonneg _)
    _ = 1 := by rw [hφ, one_mul]

/-- Active qubit support propagated backward through a `CircuitBlock m p`. -/
def blockBackwardQubits {m p : ℕ} (b : CircuitBlock m p) (S : Finset (Fin m)) : Finset (Fin m) :=
  S ∪ b.gates.foldr (fun g acc ↦ if Disjoint g.supp S then acc else g.supp ∪ acc) ∅

lemma blockBackwardQubits_def {m p : ℕ} (b : CircuitBlock m p) (S : Finset (Fin m)) :
    blockBackwardQubits b S =
      S ∪ b.gates.foldr (fun g acc ↦ if Disjoint g.supp S then acc else g.supp ∪ acc) ∅ := by rfl

@[simp, grind =] lemma mem_blockBackwardQubits {m p : ℕ} (b : CircuitBlock m p)
    (S : Finset (Fin m)) (q : Fin m) :
    q ∈ blockBackwardQubits b S ↔ q ∈ S ∨ ∃ g ∈ b.gates, ¬ Disjoint g.supp S ∧ q ∈ g.supp := by
  classical
  have hfold : ∀ gs : List (ParamGate m p),
      (gs.map (·.eval (fun _ ↦ 0))).foldr
          (fun g acc ↦ if Disjoint g.supp S then acc else g.supp ∪ acc) ∅ =
        gs.foldr (fun g acc ↦ if Disjoint g.supp S then acc else g.supp ∪ acc) ∅ := by
    intro gs; induction gs with
    | nil => rfl
    | cons g gs ih => simp only [List.map_cons, List.foldr_cons, ParamGate.eval_supp, ih]
  have heq : blockBackwardQubits b S = blockActiveSupp (b.gates.map (·.eval (fun _ ↦ 0))) S := by
    rw [blockBackwardQubits_def, blockActiveSupp_def, hfold]
  rw [heq, mem_blockActiveSupp]; simp

private lemma blockActiveSupp_eval_eq {m p : ℕ} (b : CircuitBlock m p) (θ : Fin p → ℝ)
    (S : Finset (Fin m)) :
    blockActiveSupp (b.gates.map (·.eval θ)) S = blockBackwardQubits b S := by
  ext q; rw [mem_blockActiveSupp, mem_blockBackwardQubits]; simp

/-- Backward qubit support along a list of `CircuitBlock m p` from observable support `S`. -/
def circuitBackwardQubits {m p : ℕ} :
    List (CircuitBlock m p) → Finset (Fin m) → Finset (Fin m)
  | [], S => S
  | b :: bs, S => blockBackwardQubits b (circuitBackwardQubits bs S)

@[simp, grind =] lemma circuitBackwardQubits_nil {m p : ℕ} (S : Finset (Fin m)) :
    circuitBackwardQubits ([] : List (CircuitBlock m p)) S = S := by rfl

@[simp, grind =] lemma circuitBackwardQubits_cons {m p : ℕ} (b : CircuitBlock m p)
    (bs : List (CircuitBlock m p)) (S : Finset (Fin m)) :
    circuitBackwardQubits (b :: bs) S = blockBackwardQubits b (circuitBackwardQubits bs S) := by rfl

/-- Parameter indices in a single block `b` whose gates intersect active qubit set `S`. -/
def blockPastLightCone {m p : ℕ} (b : CircuitBlock m p) (S : Finset (Fin m)) : Finset (Fin p) :=
  (b.gates.filterMap fun g ↦
    if Disjoint g.supp S then none else g.paramOpt).toFinset

@[simp, grind =] lemma mem_blockPastLightCone {m p : ℕ} (b : CircuitBlock m p)
    (S : Finset (Fin m)) (i : Fin p) :
    i ∈ blockPastLightCone b S ↔
      ∃ g ∈ b.gates, ¬ Disjoint g.supp S ∧ g.paramOpt = some i := by
  classical
  simp only [blockPastLightCone, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨g, hg, hsome⟩
    by_cases hdis : Disjoint g.supp S
    · simp [hdis] at hsome
    · exact ⟨g, hg, hdis, by simpa [hdis] using hsome⟩
  · rintro ⟨g, hg, hdis, hopt⟩
    exact ⟨g, hg, by simp [hdis, hopt]⟩

/-- **Past light cone** $\mathcal{N}_S$ of a parameterized circuit: the finset of parameter
indices `i : Fin p` that can causally influence an observable supported on `S : Finset (Fin m)`. -/
def circuitPastLightCone {m p : ℕ} :
    List (CircuitBlock m p) → Finset (Fin m) → Finset (Fin p)
  | [], _ => ∅
  | b :: bs, S =>
      blockPastLightCone b (circuitBackwardQubits bs S) ∪ circuitPastLightCone bs S

@[simp, grind =] lemma circuitPastLightCone_nil {m p : ℕ} (S : Finset (Fin m)) :
    circuitPastLightCone ([] : List (CircuitBlock m p)) S = ∅ := by rfl

@[simp, grind =] lemma circuitPastLightCone_cons {m p : ℕ} (b : CircuitBlock m p)
    (bs : List (CircuitBlock m p)) (S : Finset (Fin m)) :
    circuitPastLightCone (b :: bs) S =
      blockPastLightCone b (circuitBackwardQubits bs S) ∪ circuitPastLightCone bs S := by rfl

/-- **Future light cone** $\mathcal{M}_i$ of parameter `i : Fin p`: the finset of observable
indices `k : Fin κ` whose past light cone contains `i`. -/
def circuitFutureLightCone {m p κ : ℕ} (circuit : List (CircuitBlock m p))
    (obsSupp : Fin κ → Finset (Fin m)) (i : Fin p) : Finset (Fin κ) :=
  Finset.univ.filter fun k ↦ i ∈ circuitPastLightCone circuit (obsSupp k)

lemma circuitFutureLightCone_def {m p κ : ℕ} (circuit : List (CircuitBlock m p))
    (obsSupp : Fin κ → Finset (Fin m)) (i : Fin p) :
    circuitFutureLightCone circuit obsSupp i =
      Finset.univ.filter fun k ↦ i ∈ circuitPastLightCone circuit (obsSupp k) := by rfl

/-- Exact duality between past and future light cones: $k \in \mathcal{M}_i \iff i \in
\mathcal{N}_k$. -/
@[simp, grind =] lemma mem_circuitFutureLightCone_iff {m p κ : ℕ}
    (circuit : List (CircuitBlock m p)) (obsSupp : Fin κ → Finset (Fin m))
    (i : Fin p) (k : Fin κ) :
    k ∈ circuitFutureLightCone circuit obsSupp i ↔
      i ∈ circuitPastLightCone circuit (obsSupp k) := by
  simp [circuitFutureLightCone_def]

private lemma filter_map_eval_eq_of_eqOn {m p : ℕ} (gs : List (ParamGate m p))
    (S : Finset (Fin m)) (θ θ' : Fin p → ℝ)
    (heq : ∀ g ∈ gs, ¬ Disjoint g.supp S → ∀ i : Fin p, g.paramOpt = some i → θ i = θ' i) :
    (gs.map (·.eval θ)).filter (fun u ↦ decide (¬ Disjoint u.supp S)) =
      (gs.map (·.eval θ')).filter (fun u ↦ decide (¬ Disjoint u.supp S)) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have ih' := ih fun g' hg' ↦ heq g' (List.mem_cons_of_mem _ hg')
    rw [List.map_cons, List.filter_cons, List.map_cons, List.filter_cons, ParamGate.eval_supp,
      ParamGate.eval_supp]
    by_cases hdis : Disjoint g.supp S
    · have hf : decide (¬ Disjoint g.supp S) = false := by simp [hdis]
      simp only [hf, Bool.false_eq_true, ↓reduceIte, ih']
    · have ht : decide (¬ Disjoint g.supp S) = true := by simp [hdis]
      have hu : g.eval θ = g.eval θ' := by
        cases g with
        | fixed _ => rfl
        | rot i G hsymm hinv supp hsupp =>
          have hti := heq _ List.mem_cons_self hdis i rfl
          simp only [ParamGate.eval, hti]
      simp only [ht, ↓reduceIte, hu, ih']

/-- **Causal invariance of Heisenberg-evolved observables**: if `θ` and `θ'` agree on
`circuitPastLightCone circuit S`, then conjugation of any observable supported on `S` yields the
exact same operator supported on `circuitBackwardQubits circuit S`. -/
theorem conj_paramCircuitUnitary_eq_of_eqOn {m p : ℕ} (circuit : List (CircuitBlock m p))
    {S : Finset (Fin m)} {O : QubitSpace m →ₗ[ℂ] QubitSpace m} (hO : HasQubitSupport S O)
    {θ θ' : Fin p → ℝ} (heq : ∀ i ∈ circuitPastLightCone circuit S, θ i = θ' i) :
    ((paramCircuitUnitary circuit θ).symm.toLinearMap ∘ₗ O ∘ₗ
        (paramCircuitUnitary circuit θ).toLinearMap =
      (paramCircuitUnitary circuit θ').symm.toLinearMap ∘ₗ O ∘ₗ
        (paramCircuitUnitary circuit θ').toLinearMap) ∧
    HasQubitSupport (circuitBackwardQubits circuit S)
      ((paramCircuitUnitary circuit θ).symm.toLinearMap ∘ₗ O ∘ₗ
        (paramCircuitUnitary circuit θ).toLinearMap) := by
  induction circuit with
  | nil => exact ⟨rfl, hO⟩
  | cons b bs ih =>
    obtain ⟨hconj_bs, hsupp_bs⟩ := ih fun i hi ↦ heq i (Finset.mem_union_right _ hi)
    set S' := circuitBackwardQubits bs S
    set O₁ := (paramCircuitUnitary bs θ).symm.toLinearMap ∘ₗ O ∘ₗ
      (paramCircuitUnitary bs θ).toLinearMap
    set O₁' := (paramCircuitUnitary bs θ').symm.toLinearMap ∘ₗ O ∘ₗ
      (paramCircuitUnitary bs θ').toLinearMap
    have hred := conj_blockUnitary_eq_filter_and_hasQubitSupport hsupp_bs
      (b.gates.map (·.eval θ)) (b.pairwiseComm θ)
    have hred' := conj_blockUnitary_eq_filter_and_hasQubitSupport (hconj_bs ▸ hsupp_bs)
      (b.gates.map (·.eval θ')) (b.pairwiseComm θ')
    have hfilt := filter_map_eval_eq_of_eqOn b.gates S' θ θ' fun g hg hnd i hi ↦
      heq i (Finset.mem_union_left _ ((mem_blockPastLightCone b S' i).mpr ⟨g, hg, hnd, hi⟩))
    have hassoc : ∀ (φ : Fin p → ℝ),
        (paramCircuitUnitary (b :: bs) φ).symm.toLinearMap ∘ₗ O ∘ₗ
          (paramCircuitUnitary (b :: bs) φ).toLinearMap =
        (blockUnitary (b.gates.map (·.eval φ))).symm.toLinearMap ∘ₗ
          ((paramCircuitUnitary bs φ).symm.toLinearMap ∘ₗ O ∘ₗ
            (paramCircuitUnitary bs φ).toLinearMap) ∘ₗ
          (blockUnitary (b.gates.map (·.eval φ))).toLinearMap := fun φ ↦ by
      have h1 : (paramCircuitUnitary (b :: bs) φ).toLinearMap =
          (paramCircuitUnitary bs φ).toLinearMap ∘ₗ
            (blockUnitary (b.gates.map (·.eval φ))).toLinearMap := rfl
      have h2 : (paramCircuitUnitary (b :: bs) φ).symm.toLinearMap =
          (blockUnitary (b.gates.map (·.eval φ))).symm.toLinearMap ∘ₗ
            (paramCircuitUnitary bs φ).symm.toLinearMap := rfl
      rw [h1, h2]; simp only [LinearMap.comp_assoc]
    refine ⟨?_, ?_⟩
    · rw [hassoc θ, hassoc θ']
      change (blockUnitary (b.gates.map (·.eval θ))).symm.toLinearMap ∘ₗ O₁ ∘ₗ
          (blockUnitary (b.gates.map (·.eval θ))).toLinearMap =
        (blockUnitary (b.gates.map (·.eval θ'))).symm.toLinearMap ∘ₗ O₁' ∘ₗ
          (blockUnitary (b.gates.map (·.eval θ'))).toLinearMap
      rw [hred.1, hred'.1, hconj_bs, hfilt]
    · rw [hassoc θ, circuitBackwardQubits_cons, ← blockActiveSupp_eval_eq b θ S']; exact hred.2

/-- **Causal invariance of expectation values**: `circuitObsExpectation ψ₀ circuit O θ` depends on
`θ` only via its restriction to `circuitPastLightCone circuit S` when `HasQubitSupport S O`. -/
theorem circuitObsExpectation_eq_of_eqOn_pastLightCone {m p : ℕ} (ψ₀ : QubitSpace m)
    (circuit : List (CircuitBlock m p)) {S : Finset (Fin m)}
    {O : QubitSpace m →ₗ[ℂ] QubitSpace m} (hO : HasQubitSupport S O) {θ θ' : Fin p → ℝ}
    (heq : ∀ i ∈ circuitPastLightCone circuit S, θ i = θ' i) :
    circuitObsExpectation ψ₀ circuit O θ = circuitObsExpectation ψ₀ circuit O θ' := by
  have hconj := (conj_paramCircuitUnitary_eq_of_eqOn circuit hO heq).1
  have hid (φ : Fin p → ℝ) : circuitObsExpectation ψ₀ circuit O φ = expectationValue
      ((paramCircuitUnitary circuit φ).symm.toLinearMap ∘ₗ O ∘ₗ
        (paramCircuitUnitary circuit φ).toLinearMap) ψ₀ := by
    set U := paramCircuitUnitary circuit φ
    simp only [circuitObsExpectation_apply, expectationValue_apply, LinearMap.comp_apply]
    change (⟪U ψ₀, O (U ψ₀)⟫_ℂ).re = (⟪ψ₀, U.symm (O (U ψ₀))⟫_ℂ).re
    rw [← U.symm.inner_map_map (U ψ₀) (O (U ψ₀)), U.symm_apply_apply]
  rw [hid θ, hid θ', hconj]

/-- Number of parameterized gates in block `b` controlled by parameter index `i`. -/
def blockParamCount {m p : ℕ} (b : CircuitBlock m p) (i : Fin p) : ℕ :=
  b.gates.countP (·.usesParam i)

/-- Definitional expansion of `blockParamCount`. -/
lemma blockParamCount_def {m p : ℕ} (b : CircuitBlock m p) (i : Fin p) :
    blockParamCount b i = b.gates.countP (·.usesParam i) := by rfl

/-- Total number of parameterized gates in `circuit` controlled by parameter index `i`. -/
def circuitParamCount {m p : ℕ} (circuit : List (CircuitBlock m p)) (i : Fin p) : ℕ :=
  (circuit.map (blockParamCount · i)).sum

/-- Parameter count of an empty circuit is `0`. -/
@[simp, grind =] lemma circuitParamCount_nil {m p : ℕ} (i : Fin p) :
    circuitParamCount ([] : List (CircuitBlock m p)) i = 0 := by rfl

/-- Parameter count splits additively over the head block and tail circuit. -/
@[simp, grind =] lemma circuitParamCount_cons {m p : ℕ} (b : CircuitBlock m p)
    (bs : List (CircuitBlock m p)) (i : Fin p) :
    circuitParamCount (b :: bs) i = blockParamCount b i + circuitParamCount bs i := by rfl

private noncomputable def gateDerivStep {m p : ℕ} (g : ParamGate m p) (θ : Fin p → ℝ) (i : Fin p)
    (ψ ψ' : QubitSpace m) : QubitSpace m × QubitSpace m :=
  match g with
  | .fixed gate => (gate.unitary ψ, gate.unitary ψ')
  | .rot j G hsymm hinv _ _ =>
      let ψ₁ := pauliRotLinearIsometryEquiv G hsymm hinv (θ j) ψ
      (ψ₁, (if j = i then -Complex.I • G ψ₁ else 0) + pauliRotOp G (θ j) ψ')

private noncomputable def blockDerivStep {m p : ℕ} (gs : List (ParamGate m p)) (θ : Fin p → ℝ)
    (i : Fin p) (s : QubitSpace m × QubitSpace m) : QubitSpace m × QubitSpace m :=
  gs.foldl (fun acc g ↦ gateDerivStep g θ i acc.1 acc.2) s

private lemma blockDerivStep_cons {m p : ℕ} (g : ParamGate m p) (gs : List (ParamGate m p))
    (θ : Fin p → ℝ) (i : Fin p) (ψ ψ' : QubitSpace m) :
    blockDerivStep (g :: gs) θ i (ψ, ψ') = blockDerivStep gs θ i (gateDerivStep g θ i ψ ψ') := rfl

private noncomputable def circuitDerivState {m p : ℕ} :
    List (CircuitBlock m p) → (Fin p → ℝ) → Fin p → QubitSpace m × QubitSpace m →
      QubitSpace m × QubitSpace m
  | [], _, _, s => s
  | b :: bs, θ, i, s => circuitDerivState bs θ i (blockDerivStep b.gates θ i s)

/-- Explicit parameter derivative vector $\partial_{\theta_i}(U(\theta)\psi_0)$ for a circuit,
matching the exact derivative of `t ↦ paramCircuitUnitary circuit (Function.update θ i t) ψ₀`. -/
noncomputable def paramCircuitDerivVec {m p : ℕ} (circuit : List (CircuitBlock m p))
    (θ : Fin p → ℝ) (i : Fin p) (ψ₀ : QubitSpace m) : QubitSpace m :=
  (circuitDerivState circuit θ i (ψ₀, 0)).2

private lemma continuous_linearMap_qubit {m : ℕ} (A : QubitSpace m →ₗ[ℂ] QubitSpace m) :
    Continuous A := LinearMap.continuous_of_finiteDimensional A

private lemma continuous_pauliRotOp {m : ℕ} (G : QubitSpace m →ₗ[ℂ] QubitSpace m)
    {α : Type*} [TopologicalSpace α] {a : α → ℝ} (ha : Continuous a)
    {ψ : α → QubitSpace m} (hψ : Continuous ψ) :
    Continuous (fun x ↦ pauliRotOp G (a x) (ψ x)) :=
  ((Complex.continuous_cos.comp (Complex.continuous_ofReal.comp ha)).smul hψ).sub
    ((continuous_const.mul (Complex.continuous_sin.comp
      (Complex.continuous_ofReal.comp ha))).smul ((continuous_linearMap_qubit G).comp hψ))

private lemma continuous_gateDerivStep {m p : ℕ} (g : ParamGate m p) (i : Fin p)
    {ψ ψ' : (Fin p → ℝ) → QubitSpace m} (hψ : Continuous ψ) (hψ' : Continuous ψ') :
    Continuous (fun θ ↦ (gateDerivStep g θ i (ψ θ) (ψ' θ)).1) ∧
      Continuous (fun θ ↦ (gateDerivStep g θ i (ψ θ) (ψ' θ)).2) := by
  cases g with
  | fixed gate => exact ⟨gate.unitary.continuous.comp hψ, gate.unitary.continuous.comp hψ'⟩
  | rot j G hsymm hinv supp hsupp =>
    have h1 := continuous_pauliRotOp G (continuous_apply j) hψ
    have h2 := continuous_pauliRotOp G (continuous_apply j) hψ'
    refine ⟨by simpa [gateDerivStep] using h1, ?_⟩
    by_cases hji : j = i
    · subst hji
      have hadd : Continuous (fun θ ↦
          -Complex.I • G (pauliRotOp G (θ j) (ψ θ)) + pauliRotOp G (θ j) (ψ' θ)) :=
        ((continuous_const (y := (-Complex.I : ℂ))).smul
          ((continuous_linearMap_qubit G).comp h1)).add h2
      simpa [gateDerivStep] using hadd
    · simpa [gateDerivStep, hji] using h2

private lemma continuous_blockDerivStep {m p : ℕ} (gs : List (ParamGate m p)) (i : Fin p)
    {ψ ψ' : (Fin p → ℝ) → QubitSpace m} (hψ : Continuous ψ) (hψ' : Continuous ψ') :
    Continuous (fun θ ↦ (blockDerivStep gs θ i (ψ θ, ψ' θ)).1) ∧
      Continuous (fun θ ↦ (blockDerivStep gs θ i (ψ θ, ψ' θ)).2) := by
  induction gs generalizing ψ ψ' with
  | nil => exact ⟨hψ, hψ'⟩
  | cons g gs ih => obtain ⟨h1, h2⟩ := continuous_gateDerivStep g i hψ hψ'; exact ih h1 h2

private lemma continuous_circuitDerivState {m p : ℕ} (circuit : List (CircuitBlock m p))
    (i : Fin p) {ψ ψ' : (Fin p → ℝ) → QubitSpace m}
    (hψ : Continuous ψ) (hψ' : Continuous ψ') :
    Continuous (fun θ ↦ (circuitDerivState circuit θ i (ψ θ, ψ' θ)).1) ∧
      Continuous (fun θ ↦ (circuitDerivState circuit θ i (ψ θ, ψ' θ)).2) := by
  induction circuit generalizing ψ ψ' with
  | nil => exact ⟨hψ, hψ'⟩
  | cons b bs ih => obtain ⟨h1, h2⟩ := continuous_blockDerivStep b.gates i hψ hψ'; exact ih h1 h2

private lemma gateDerivStep_fst {m p : ℕ} (g : ParamGate m p) (θ : Fin p → ℝ) (i : Fin p)
    (ψ ψ' : QubitSpace m) : (gateDerivStep g θ i ψ ψ').1 = g.unitary θ ψ := by cases g <;> rfl

private lemma blockDerivStep_fst {m p : ℕ} (gs : List (ParamGate m p)) (θ : Fin p → ℝ) (i : Fin p)
    (ψ ψ' : QubitSpace m) :
    (blockDerivStep gs θ i (ψ, ψ')).1 = blockUnitary (gs.map (·.eval θ)) ψ := by
  induction gs generalizing ψ ψ' with
  | nil => rfl
  | cons g gs ih =>
    have hpair : gateDerivStep g θ i ψ ψ' =
        (g.unitary θ ψ, (gateDerivStep g θ i ψ ψ').2) := Prod.ext (gateDerivStep_fst _ _ _ _ _) rfl
    rw [blockDerivStep_cons, hpair, ih]
    simp only [List.map_cons, blockUnitary_cons, LinearIsometryEquiv.trans_apply,
      ParamGate.eval_unitary]

/-- Continuity of `θ ↦ paramCircuitUnitary circuit θ ψ₀` on `Fin p → ℝ`. -/
theorem continuous_paramCircuitUnitary {m p : ℕ} (circuit : List (CircuitBlock m p))
    (ψ₀ : QubitSpace m) : Continuous (fun θ : Fin p → ℝ ↦ paramCircuitUnitary circuit θ ψ₀) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hconst : (fun θ : Fin 0 → ℝ ↦ paramCircuitUnitary circuit θ ψ₀) =
        fun _ ↦ paramCircuitUnitary circuit 0 ψ₀ := funext fun θ ↦ by rw [Subsingleton.elim θ 0]
    exact hconst ▸ continuous_const
  · let i₀ : Fin p := ⟨0, hp⟩
    have h1 : ∀ (cs : List (CircuitBlock m p)) (φ : Fin p → ℝ) (ψ ψ' : QubitSpace m),
        (circuitDerivState cs φ i₀ (ψ, ψ')).1 = paramCircuitUnitary cs φ ψ := by
      intro cs; induction cs with
      | nil => intro _ _ _; rfl
      | cons b bs ih =>
        intro φ ψ ψ'
        have hb : blockDerivStep b.gates φ i₀ (ψ, ψ') =
            (blockUnitary (b.gates.map (·.eval φ)) ψ, (blockDerivStep b.gates φ i₀ (ψ, ψ')).2) :=
          Prod.ext (blockDerivStep_fst b.gates φ i₀ ψ ψ') rfl
        rw [circuitDerivState, hb]; simpa [paramCircuitUnitary_cons] using ih φ _ _
    have hcont := (continuous_circuitDerivState circuit i₀
      (continuous_const (y := ψ₀)) (continuous_const (y := (0 : QubitSpace m)))).1
    simpa only [h1] using hcont

/-- Continuity of the parameter gradient vector `θ ↦ paramCircuitDerivVec circuit θ i ψ₀`. -/
theorem continuous_paramCircuitDerivVec {m p : ℕ} (circuit : List (CircuitBlock m p))
    (i : Fin p) (ψ₀ : QubitSpace m) :
    Continuous (fun θ : Fin p → ℝ ↦ paramCircuitDerivVec circuit θ i ψ₀) :=
  (continuous_circuitDerivState circuit i (continuous_const (y := ψ₀))
    (continuous_const (y := (0 : QubitSpace m)))).2

private lemma hasDerivAt_paramGate_comp {m p : ℕ} (g : ParamGate m p) (θ : Fin p → ℝ)
    (i : Fin p) {ψ : ℝ → QubitSpace m} {ψ' : QubitSpace m} {t₀ : ℝ}
    (hψ : HasDerivAt ψ ψ' t₀) :
    HasDerivAt (fun t : ℝ ↦ g.unitary (Function.update θ i t) (ψ t))
      (gateDerivStep g (Function.update θ i t₀) i (ψ t₀) ψ').2 t₀ ∧
    ‖(gateDerivStep g (Function.update θ i t₀) i (ψ t₀) ψ').2‖ ≤
      ‖ψ'‖ + (if g.usesParam i then ‖ψ t₀‖ else 0) := by
  classical
  cases g with
  | fixed gate =>
    refine ⟨((gate.unitary.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt
      ).comp_hasDerivAt t₀ hψ, by simp [gateDerivStep]⟩
  | rot j G hsymm hinv supp hsupp =>
    by_cases hji : j = i
    · subst hji
      let c₁ : ℝ → ℂ := fun t ↦ Complex.cos (t : ℂ)
      let c₂ : ℝ → ℂ := fun t ↦ Complex.I * Complex.sin (t : ℂ)
      have hc₁ := (Complex.hasDerivAt_cos (t₀ : ℂ)).comp_ofReal
      have hc₂ := ((Complex.hasDerivAt_sin (t₀ : ℂ)).comp_ofReal).const_mul Complex.I
      have hGψ := (G.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t₀ hψ
      have heq_fun : (fun t ↦ (ParamGate.rot j G hsymm hinv supp hsupp).unitary
            (Function.update θ j t) (ψ t)) = fun t ↦ c₁ t • ψ t - c₂ t • G (ψ t) := by
        funext t; simp [pauliRotOp_apply, Function.update_self, c₁, c₂]
      let φ₁ := pauliRotOp G t₀ (ψ t₀)
      let φ' := -Complex.I • G φ₁ + pauliRotOp G t₀ ψ'
      have hstep_eq : (gateDerivStep (ParamGate.rot j G hsymm hinv supp hsupp)
          (Function.update θ j t₀) j (ψ t₀) ψ').2 = φ' := by
        simp [gateDerivStep, Function.update_self, φ', φ₁]
      have hderiv_eq : (c₁ t₀ • ψ' + (-Complex.sin (t₀ : ℂ)) • ψ t₀) -
          (c₂ t₀ • G ψ' + (Complex.I * Complex.cos (t₀ : ℂ)) • G (ψ t₀)) = φ' := by
        have hGG : G (G (ψ t₀)) = ψ t₀ := DFunLike.congr_fun hinv (ψ t₀)
        have hI : (-Complex.I) * (Complex.I * Complex.sin (t₀ : ℂ)) = Complex.sin (t₀ : ℂ) := by
          rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
        simp only [φ', φ₁, c₁, c₂, pauliRotOp_apply, map_sub, map_smul, hGG, smul_sub, smul_smul,
          hI]; module
      have hGnorm : ∀ v : QubitSpace m, ‖G v‖ = ‖v‖ := norm_of_inner_eq fun a b ↦ by
        have hGG : G (G b) = b := DFunLike.congr_fun hinv b; rw [hsymm a (G b), hGG]
      have hnorm : ‖φ'‖ ≤ ‖ψ'‖ + ‖ψ t₀‖ := (norm_add_le _ _).trans_eq <| by
        rw [norm_smul, norm_neg, Complex.norm_I, one_mul, hGnorm, norm_pauliRotOp hsymm hinv,
          norm_pauliRotOp hsymm hinv, add_comm]
      rw [hstep_eq]
      exact ⟨by rw [heq_fun, ← hderiv_eq]; exact (hc₁.smul hψ).sub (hc₂.smul hGψ),
        by simpa using hnorm⟩
    · have heq_fun : (fun t ↦ (ParamGate.rot j G hsymm hinv supp hsupp).unitary
            (Function.update θ i t) (ψ t)) =
          fun t ↦ (pauliRotLinearIsometryEquiv G hsymm hinv (θ j)) (ψ t) := by
        funext t; simp [Function.update_of_ne hji]
      let U := pauliRotLinearIsometryEquiv G hsymm hinv (θ j)
      have hstep_eq : (gateDerivStep (ParamGate.rot j G hsymm hinv supp hsupp)
          (Function.update θ i t₀) i (ψ t₀) ψ').2 = U ψ' := by
        simp [gateDerivStep, hji, U]
      rw [hstep_eq]
      refine ⟨heq_fun ▸ ((U.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt
        ).comp_hasDerivAt t₀ hψ, by simp [hji, U.norm_map ψ']⟩

private lemma hasDerivAt_blockUnitary_comp {m p : ℕ} (gs : List (ParamGate m p))
    (θ : Fin p → ℝ) (i : Fin p) {ψ : ℝ → QubitSpace m} {ψ' : QubitSpace m} {t₀ : ℝ}
    (hψ : HasDerivAt ψ ψ' t₀) (hconst : ∀ t, ‖ψ t‖ = ‖ψ t₀‖) :
    HasDerivAt (fun t ↦ blockUnitary (gs.map (·.eval (Function.update θ i t))) (ψ t))
      (blockDerivStep gs (Function.update θ i t₀) i (ψ t₀, ψ')).2 t₀ ∧
    ‖(blockDerivStep gs (Function.update θ i t₀) i (ψ t₀, ψ')).2‖ ≤
      ‖ψ'‖ + (gs.countP (·.usesParam i) : ℝ) * ‖ψ t₀‖ := by
  induction gs generalizing ψ ψ' with
  | nil => refine ⟨by simpa [blockDerivStep] using hψ, by simp [blockDerivStep]⟩
  | cons g gs ih =>
    obtain ⟨hφ₁, hnorm₁⟩ := hasDerivAt_paramGate_comp g θ i hψ
    have hconst₁ : ∀ t, ‖g.unitary (Function.update θ i t) (ψ t)‖ =
        ‖g.unitary (Function.update θ i t₀) (ψ t₀)‖ := fun t ↦ by simp [hconst t]
    obtain ⟨hφ₂, hnorm₂⟩ := ih hφ₁ hconst₁
    have hpair : gateDerivStep g (Function.update θ i t₀) i (ψ t₀) ψ' =
        (g.unitary (Function.update θ i t₀) (ψ t₀),
          (gateDerivStep g (Function.update θ i t₀) i (ψ t₀) ψ').2) :=
      Prod.ext (gateDerivStep_fst _ _ _ _ _) rfl
    rw [blockDerivStep_cons, hpair]
    refine ⟨by simpa using hφ₂, ?_⟩
    rw [LinearIsometryEquiv.norm_map] at hnorm₂
    by_cases hu : g.usesParam i
    · simp only [List.countP_cons, hu, ↓reduceIte, Nat.cast_add, Nat.cast_one] at hnorm₁ ⊢; linarith
    · simp only [List.countP_cons, hu, Bool.false_eq_true, ↓reduceIte, add_zero] at hnorm₁ ⊢
      linarith

private lemma hasDerivAt_paramCircuitUnitary_aux {m p : ℕ} (cs : List (CircuitBlock m p))
    (θ : Fin p → ℝ) (i : Fin p) {ψ : ℝ → QubitSpace m} {ψ' : QubitSpace m} {t₀ : ℝ}
    (hψ : HasDerivAt ψ ψ' t₀) (hconst : ∀ t, ‖ψ t‖ = ‖ψ t₀‖) :
    HasDerivAt (fun t ↦ paramCircuitUnitary cs (Function.update θ i t) (ψ t))
      (circuitDerivState cs (Function.update θ i t₀) i (ψ t₀, ψ')).2 t₀ ∧
    ‖(circuitDerivState cs (Function.update θ i t₀) i (ψ t₀, ψ')).2‖ ≤
      ‖ψ'‖ + (circuitParamCount cs i : ℝ) * ‖ψ t₀‖ := by
  induction cs generalizing ψ ψ' with
  | nil => refine ⟨by simpa [circuitDerivState] using hψ, by simp [circuitDerivState]⟩
  | cons b bs ih =>
    obtain ⟨hφ₁, hle₁⟩ := hasDerivAt_blockUnitary_comp b.gates θ i hψ hconst
    have hconst₁ : ∀ t, ‖blockUnitary (b.gates.map (·.eval (Function.update θ i t))) (ψ t)‖ =
        ‖blockUnitary (b.gates.map (·.eval (Function.update θ i t₀))) (ψ t₀)‖ := fun t ↦ by
      simp [hconst t]
    obtain ⟨hφ₂, hle₂⟩ := ih hφ₁ hconst₁
    have hb_pair : blockDerivStep b.gates (Function.update θ i t₀) i (ψ t₀, ψ') =
        (blockUnitary (b.gates.map (·.eval (Function.update θ i t₀))) (ψ t₀),
          (blockDerivStep b.gates (Function.update θ i t₀) i (ψ t₀, ψ')).2) :=
      Prod.ext (blockDerivStep_fst _ _ _ _ _) rfl
    rw [circuitDerivState, hb_pair]
    refine ⟨by simpa [paramCircuitUnitary_cons] using hφ₂, ?_⟩
    rw [LinearIsometryEquiv.norm_map] at hle₂
    have hcount : (circuitParamCount (b :: bs) i : ℝ) * ‖ψ t₀‖ =
        (b.gates.countP (·.usesParam i) : ℝ) * ‖ψ t₀‖ + (circuitParamCount bs i : ℝ) * ‖ψ t₀‖ := by
      simp [blockParamCount, add_mul]
    linarith

/-- Exact `HasDerivAt` for `t ↦ paramCircuitUnitary circuit (Function.update θ i t) ψ₀`
with derivative vector `paramCircuitDerivVec circuit (Function.update θ i t₀) i ψ₀`. -/
theorem hasDerivAt_paramCircuitUnitary {m p : ℕ} (circuit : List (CircuitBlock m p))
    (θ : Fin p → ℝ) (i : Fin p) (ψ₀ : QubitSpace m) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ paramCircuitUnitary circuit (Function.update θ i t) ψ₀)
      (paramCircuitDerivVec circuit (Function.update θ i t₀) i ψ₀) t₀ ∧
    ‖paramCircuitDerivVec circuit (Function.update θ i t₀) i ψ₀‖ ≤
      (circuitParamCount circuit i : ℝ) * ‖ψ₀‖ := by
  simpa [paramCircuitDerivVec] using
    hasDerivAt_paramCircuitUnitary_aux circuit θ i (hasDerivAt_const t₀ ψ₀) fun _ ↦ rfl

/-- Exact partial derivative of `circuitObsExpectation ψ₀ circuit O` in coordinate `i` when
`O` is Hermitian (`O.IsSymmetric`). -/
theorem hasDerivAt_circuitObsExpectation {m p : ℕ} (ψ₀ : QubitSpace m)
    (circuit : List (CircuitBlock m p)) {O : QubitSpace m →ₗ[ℂ] QubitSpace m}
    (hO : O.IsSymmetric) (θ : Fin p → ℝ) (i : Fin p) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ circuitObsExpectation ψ₀ circuit O (Function.update θ i t))
      (2 * (⟪paramCircuitDerivVec circuit (Function.update θ i t₀) i ψ₀,
        O (paramCircuitUnitary circuit (Function.update θ i t₀) ψ₀)⟫_ℂ).re) t₀ := by
  have hψ := (hasDerivAt_paramCircuitUnitary circuit θ i ψ₀ t₀).1
  have hOψ := (O.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t₀ hψ
  let : InnerProductSpace ℝ (QubitSpace m) := InnerProductSpace.rclikeToReal ℂ _
  set ψ' := paramCircuitDerivVec circuit (Function.update θ i t₀) i ψ₀
  set φ := paramCircuitUnitary circuit (Function.update θ i t₀) ψ₀
  have hsym_re : ⟪φ, O ψ'⟫_ℝ + ⟪ψ', O φ⟫_ℝ = 2 * (⟪ψ', O φ⟫_ℂ).re := by
    have hconj : (⟪φ, O ψ'⟫_ℂ).re = (⟪ψ', O φ⟫_ℂ).re := by
      simpa [hO ψ' φ] using inner_re_symm (𝕜 := ℂ) φ (O ψ')
    change (⟪φ, O ψ'⟫_ℂ).re + (⟪ψ', O φ⟫_ℂ).re = 2 * (⟪ψ', O φ⟫_ℂ).re
    rw [hconj]; ring
  exact (hψ.inner ℝ hOψ).congr_deriv hsym_re

/-- Explicit formula for the partial derivative of `circuitObsExpectation ψ₀ circuit O` at `θ`. -/
theorem deriv_circuitObsExpectation_eq {m p : ℕ} (ψ₀ : QubitSpace m)
    (circuit : List (CircuitBlock m p)) {O : QubitSpace m →ₗ[ℂ] QubitSpace m}
    (hO : O.IsSymmetric) (θ : Fin p → ℝ) (i : Fin p) :
    deriv (fun t ↦ circuitObsExpectation ψ₀ circuit O (Function.update θ i t)) (θ i) =
      2 * (⟪paramCircuitDerivVec circuit θ i ψ₀,
        O (paramCircuitUnitary circuit θ ψ₀)⟫_ℂ).re := by
  simpa only [Function.update_eq_self] using
    (hasDerivAt_circuitObsExpectation ψ₀ circuit hO θ i (θ i)).deriv

/-- Continuity of the coordinatewise partial derivative of `circuitObsExpectation`
for any Hermitian observable `O`. -/
theorem continuous_deriv_circuitObsExpectation {m p : ℕ} (ψ₀ : QubitSpace m)
    (circuit : List (CircuitBlock m p)) {O : QubitSpace m →ₗ[ℂ] QubitSpace m}
    (hO : O.IsSymmetric) (i : Fin p) :
    Continuous (fun θ : Fin p → ℝ ↦
      deriv (fun t ↦ circuitObsExpectation ψ₀ circuit O (Function.update θ i t)) (θ i)) := by
  simp_rw [deriv_circuitObsExpectation_eq ψ₀ circuit hO _ i]
  exact continuous_const.mul (Complex.continuous_re.comp
    ((continuous_paramCircuitDerivVec circuit i ψ₀).inner
      ((continuous_linearMap_qubit O).comp (continuous_paramCircuitUnitary circuit ψ₀))))

/-- Differentiability of `t ↦ circuitObsExpectation ψ₀ circuit O (Function.update θ i t)`
for any Hermitian observable `O`. -/
theorem differentiableAt_circuitObsExpectation {m p : ℕ} (ψ₀ : QubitSpace m)
    (circuit : List (CircuitBlock m p)) {O : QubitSpace m →ₗ[ℂ] QubitSpace m}
    (hO : O.IsSymmetric) (θ : Fin p → ℝ) (i : Fin p) (t₀ : ℝ) :
    DifferentiableAt ℝ (fun t ↦ circuitObsExpectation ψ₀ circuit O (Function.update θ i t)) t₀ :=
  (hasDerivAt_circuitObsExpectation ψ₀ circuit hO θ i t₀).differentiableAt

/-- **Uniform gradient bound**: for a normalized initial state `ψ₀` and a contraction Hermitian
observable `O` (`∀ ψ, ‖O ψ‖ ≤ ‖ψ‖`),
`|∂_i f_k(θ)| ≤ 2 * circuitParamCount circuit i` (in particular `≤ 2` when each parameter controls
at most one gate). -/
theorem abs_deriv_circuitObsExpectation_le {m p : ℕ} {ψ₀ : QubitSpace m}
    (hψ₀ : IsNormalizedState ψ₀) (circuit : List (CircuitBlock m p))
    {O : QubitSpace m →ₗ[ℂ] QubitSpace m} (hOsymm : O.IsSymmetric)
    (hOnorm : ∀ ψ : QubitSpace m, ‖O ψ‖ ≤ ‖ψ‖) (θ : Fin p → ℝ) (i : Fin p) :
    |deriv (fun t ↦ circuitObsExpectation ψ₀ circuit O (Function.update θ i t)) (θ i)| ≤
      2 * (circuitParamCount circuit i : ℝ) := by
  rw [deriv_circuitObsExpectation_eq ψ₀ circuit hOsymm θ i]
  set ψ' := paramCircuitDerivVec circuit θ i ψ₀; set φ := paramCircuitUnitary circuit θ ψ₀
  have hnorm : ‖ψ'‖ ≤ (circuitParamCount circuit i : ℝ) * ‖ψ₀‖ := by
    simpa [ψ'] using (hasDerivAt_paramCircuitUnitary circuit θ i ψ₀ (θ i)).2
  have hφ : ‖φ‖ = 1 := by simpa [φ] using hψ₀.norm_eq_one
  calc |2 * (⟪ψ', O φ⟫_ℂ).re| = 2 * |(⟪ψ', O φ⟫_ℂ).re| := by rw [abs_mul, abs_of_pos zero_lt_two]
    _ ≤ 2 * (‖ψ'‖ * ‖O φ‖) := by
        gcongr; exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ 2 * (((circuitParamCount circuit i : ℝ) * ‖ψ₀‖) * ‖φ‖) := by gcongr; exact hOnorm φ
    _ = 2 * (circuitParamCount circuit i : ℝ) := by rw [hψ₀.norm_eq_one, hφ, mul_one, mul_one]

/-- If parameter `i` lies outside the past light cone of observable support `S`, then
`∂_i f(θ) = 0`. -/
theorem deriv_circuitObsExpectation_eq_zero_of_notMem {m p : ℕ} (ψ₀ : QubitSpace m)
    (circuit : List (CircuitBlock m p)) {S : Finset (Fin m)}
    {O : QubitSpace m →ₗ[ℂ] QubitSpace m} (hO : HasQubitSupport S O)
    {θ : Fin p → ℝ} {i : Fin p} (hi : i ∉ circuitPastLightCone circuit S) :
    deriv (fun t ↦ circuitObsExpectation ψ₀ circuit O (Function.update θ i t)) (θ i) = 0 := by
  have hconst : (fun t ↦ circuitObsExpectation ψ₀ circuit O (Function.update θ i t)) =
      fun _ ↦ circuitObsExpectation ψ₀ circuit O θ := funext fun t ↦
    circuitObsExpectation_eq_of_eqOn_pastLightCone ψ₀ circuit hO fun j hj ↦
      Function.update_of_ne (by rintro rfl; exact hi hj) _ _
  rw [hconst, deriv_const]

/-- **Future-light-cone invariance of all partial derivatives**: if observable `k` is outside the
future light cone of parameter `i`, then changing parameter `i` leaves every partial derivative
`∂_j f_k` completely unchanged. -/
theorem deriv_circuitObsExpectation_eq_of_notMem_futureLightCone {m p κ : ℕ} (ψ₀ : QubitSpace m)
    (circuit : List (CircuitBlock m p)) (obsSupp : Fin κ → Finset (Fin m))
    (O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m) (hO : ∀ k, HasQubitSupport (obsSupp k) (O k))
    {i : Fin p} {k : Fin κ} (hk : k ∉ circuitFutureLightCone circuit obsSupp i)
    {θ θ' : Fin p → ℝ} (hagree : ∀ r : Fin p, r ≠ i → θ r = θ' r) (j : Fin p) :
    deriv (fun t ↦ circuitObsExpectation ψ₀ circuit (O k) (Function.update θ j t)) (θ j) =
      deriv (fun t ↦ circuitObsExpectation ψ₀ circuit (O k) (Function.update θ' j t)) (θ' j) := by
  have hi : i ∉ circuitPastLightCone circuit (obsSupp k) := by
    simpa [mem_circuitFutureLightCone_iff] using hk
  by_cases hji : j = i
  · subst hji
    rw [deriv_circuitObsExpectation_eq_zero_of_notMem ψ₀ circuit (hO k) hi,
      deriv_circuitObsExpectation_eq_zero_of_notMem ψ₀ circuit (hO k) hi]
  · have heval : (fun t ↦ circuitObsExpectation ψ₀ circuit (O k) (Function.update θ j t)) =
        fun t ↦ circuitObsExpectation ψ₀ circuit (O k) (Function.update θ' j t) := funext fun t ↦
      circuitObsExpectation_eq_of_eqOn_pastLightCone ψ₀ circuit (hO k) fun r hr ↦ by
        by_cases hrj : r = j
        · subst hrj; simp
        · simp [Function.update_of_ne hrj, hagree r fun h ↦ hi (h ▸ hr)]
    rw [heval, hagree j hji]

end ParameterizedCircuitsAndGradients

end QuantumInformation

end
