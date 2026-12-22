module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Weyl Canonical Commutation Relations and Directional Eigenbasis Incompatibility

Unitary representations of the Weyl canonical commutation relations (CCR) on a complex Hilbert
space, together with Halvorson's no-continuity directional eigenbasis incompatibility theorems and
explicit non-separable position and momentum Weyl representations on
$\ell^2(\mathbb{R}, \mathbb{C})$.

## Main declarations

- `InnerProductSpace.WeylRepresentation`: bundled unitary representation of the Weyl CCRs on a
  complex Hilbert space `H`, with `CoeFun`, `@[ext]`, `apply_zero_zero`, `adjoint_apply`,
  `norm_apply`, `mul_apply_fst_zero`, `mul_apply_zero_snd`, `mul_apply_comm`,
  `polar_mul_apply_comm`, and `mem_unitary`.
- `InnerProductSpace.HasEigenvectorBasis`, `InnerProductSpace.HasSimultaneousEigenvectorBasis`:
  existence of an orthonormal set with dense span consisting of eigenvectors of one bounded
  operator or a family of bounded operators, together with `_def`, `_iff`, `of_hilbertBasis`, and
  `exists_hilbertBasis` APIs.
- `ContinuousLinearMap.no_eigenvector_of_braiding`: an operator braiding unitarily with an
  operator having an eigenvector basis by an infinite-order phase $\zeta$ admits no nonzero
  eigenvectors.
- `InnerProductSpace.WeylRepresentation.no_simultaneous_eigenvector_of_hasEigenvectorBasis`,
  `InnerProductSpace.WeylRepresentation.no_eigenvector_of_hasEigenvectorBasis_of_irrational`,
  `InnerProductSpace.WeylRepresentation.no_eigenvector_of_hasSimultaneousEigenvectorBasis`:
  Halvorson's directional complementarity theorems without continuity assumptions.
- `InnerProductSpace.positionWeyl`, `InnerProductSpace.momentumWeyl`: concrete Weyl
  representations on `lp (fun _ : ℝ ↦ ℂ) 2` admitting simultaneous position (`b = 0`) and
  momentum (`a = 0`) eigenvector bases (`positionWeyl_hasSimultaneousEigenvectorBasis`,
  `momentumWeyl_hasSimultaneousEigenvectorBasis`).

## References

* Miguel Gallego, *Hilbert space separability and the Einstein-Podolsky-Rosen state*,
  arXiv:2412.01897 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Real Submodule Filter
open scoped InnerProductSpace ENNReal lp ComplexConjugate

namespace InnerProductSpace

/-! ### Weyl CCR Representations -/

/-- A unitary representation of the Weyl canonical commutation relations (CCR) on a complex
Hilbert space `H`, associating a unitary operator `W (a, b)` to each `(a, b) : ℝ × ℝ` subject to
`W (a₁, a₂) * W (b₁, b₂) = exp (I * (a₁ * b₂ - a₂ * b₁) / 2) • W (a₁ + b₁, a₂ + b₂)`. -/
structure WeylRepresentation (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- The underlying family of bounded linear operators indexed by `ℝ × ℝ`. -/
  toFun : ℝ × ℝ → (H →L[ℂ] H)
  /-- Every Weyl operator `toFun (a, b)` is unitary. -/
  unitary_toFun : ∀ a b : ℝ, toFun (a, b) ∈ unitary (H →L[ℂ] H)
  /-- The Weyl canonical commutation relation in symmetric phase form. -/
  ccr : ∀ a₁ a₂ b₁ b₂ : ℝ,
    toFun (a₁, a₂) * toFun (b₁, b₂) =
      Complex.exp (Complex.I * ((a₁ : ℂ) * b₂ - a₂ * b₁) / 2) •
        toFun (a₁ + b₁, a₂ + b₂)

namespace WeylRepresentation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Underlying function projection of a Weyl representation for function coercion. -/
@[coe] def coeFn (W : WeylRepresentation H) : ℝ × ℝ → (H →L[ℂ] H) := W.toFun

instance instCoeFun :
    CoeFun (WeylRepresentation H) (fun _ ↦ ℝ × ℝ → (H →L[ℂ] H)) :=
  ⟨WeylRepresentation.coeFn⟩

/-- The underlying field `W.toFun` agrees with the function coercion of `W`. -/
@[simp, grind =]
theorem toFun_eq_coe (W : WeylRepresentation H) : W.toFun = W := by rfl

/-- Two Weyl representations are equal iff they agree pointwise on `ℝ × ℝ`. -/
@[ext]
theorem ext {W₁ W₂ : WeylRepresentation H} (h : ∀ p : ℝ × ℝ, W₁ p = W₂ p) : W₁ = W₂ := by
  cases W₁; cases W₂; simp only [mk.injEq]; exact funext h

/-- Unitarity of `W (a, b)` in `unitary (H →L[ℂ] H)`. -/
theorem mem_unitary (W : WeylRepresentation H) (a b : ℝ) :
    W (a, b) ∈ unitary (H →L[ℂ] H) :=
  W.unitary_toFun a b

/-- The canonical commutation relation evaluated on coerced `W`. -/
theorem ccr_apply (W : WeylRepresentation H) (a₁ a₂ b₁ b₂ : ℝ) :
    W (a₁, a₂) * W (b₁, b₂) =
      Complex.exp (Complex.I * ((a₁ : ℂ) * b₂ - a₂ * b₁) / 2) • W (a₁ + b₁, a₂ + b₂) :=
  W.ccr a₁ a₂ b₁ b₂

/-- Unitarity implies norm preservation: `‖W (a, b) x‖ = ‖x‖`. -/
@[simp, grind =]
theorem norm_apply (W : WeylRepresentation H) (a b : ℝ) (x : H) :
    ‖W (a, b) x‖ = ‖x‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (W.mem_unitary a b) x

/-- At the origin `(0, 0)`, a Weyl representation evaluates to the identity operator `1`. -/
@[simp]
theorem apply_zero_zero (W : WeylRepresentation H) : W (0, 0) = 1 := by
  have hmul : W (0, 0) * W (0, 0) = W (0, 0) := by
    simpa using W.ccr_apply 0 0 0 0
  have hu : star (W (0, 0)) * W (0, 0) = 1 := Unitary.star_mul_self_of_mem (W.mem_unitary 0 0)
  calc
    W (0, 0) = 1 * W (0, 0) := (one_mul _).symm
    _ = (star (W (0, 0)) * W (0, 0)) * W (0, 0) := by rw [hu]
    _ = star (W (0, 0)) * (W (0, 0) * W (0, 0)) := by rw [mul_assoc]
    _ = star (W (0, 0)) * W (0, 0) := by rw [hmul]
    _ = 1 := hu

/-- The Hilbert adjoint of `W (a, b)` is `W (-a, -b)`. -/
@[simp]
theorem adjoint_apply (W : WeylRepresentation H) (a b : ℝ) :
    ContinuousLinearMap.adjoint (W (a, b)) = W (-a, -b) := by
  have hccr : W (a, b) * W (-a, -b) = 1 := by
    have h0 := W.ccr_apply a b (-a) (-b)
    have harg : Complex.I * ((a : ℂ) * (-b : ℝ) - (b : ℂ) * (-a : ℝ)) / 2 = 0 := by
      push_cast; ring
    rw [harg, Complex.exp_zero, one_smul, add_neg_cancel, add_neg_cancel, W.apply_zero_zero] at h0
    exact h0
  have hstar : star (W (a, b)) * W (a, b) = 1 :=
    Unitary.star_mul_self_of_mem (W.mem_unitary a b)
  calc
    ContinuousLinearMap.adjoint (W (a, b))
        = star (W (a, b)) := (ContinuousLinearMap.star_eq_adjoint _).symm
    _ = star (W (a, b)) * 1 := (mul_one _).symm
    _ = star (W (a, b)) * (W (a, b) * W (-a, -b)) := by rw [hccr]
    _ = (star (W (a, b)) * W (a, b)) * W (-a, -b) := by rw [mul_assoc]
    _ = 1 * W (-a, -b) := by rw [hstar]
    _ = W (-a, -b) := one_mul _

/-- Factoring `W (a, b)` as a phase times `W (a, 0) * W (0, b)`. -/
theorem mul_apply_fst_zero (W : WeylRepresentation H) (a b : ℝ) :
    W (a, 0) * W (0, b) = Complex.exp (Complex.I * ((a : ℂ) * b) / 2) • W (a, b) := by
  simpa using W.ccr_apply a 0 0 b

/-- Factoring `W (a, b)` as a phase times `W (0, b) * W (a, 0)`. -/
theorem mul_apply_zero_snd (W : WeylRepresentation H) (a b : ℝ) :
    W (0, b) * W (a, 0) = Complex.exp (-(Complex.I * ((a : ℂ) * b) / 2)) • W (a, b) := by
  have h := W.ccr_apply 0 b a 0
  have harg :
      Complex.I * (((0 : ℝ) : ℂ) * (0 : ℝ) - (b : ℂ) * a) / 2 =
        -(Complex.I * ((a : ℂ) * b) / 2) := by
    push_cast; ring
  rw [harg, zero_add, add_zero] at h
  exact h

/-- General braiding identity:
`W (a₁, a₂) * W (b₁, b₂) = exp (I * (a₁ * b₂ - a₂ * b₁)) • (W (b₁, b₂) * W (a₁, a₂))`. -/
theorem mul_apply_comm (W : WeylRepresentation H) (a₁ a₂ b₁ b₂ : ℝ) :
    W (a₁, a₂) * W (b₁, b₂) =
      Complex.exp (Complex.I * ((a₁ : ℂ) * b₂ - a₂ * b₁)) • (W (b₁, b₂) * W (a₁, a₂)) := by
  have h1 := W.ccr_apply a₁ a₂ b₁ b₂
  have h2 := W.ccr_apply b₁ b₂ a₁ a₂
  have hexp :
      Complex.exp (Complex.I * ((a₁ : ℂ) * b₂ - a₂ * b₁)) *
        Complex.exp (Complex.I * ((b₁ : ℂ) * a₂ - b₂ * a₁) / 2) =
      Complex.exp (Complex.I * ((a₁ : ℂ) * b₂ - a₂ * b₁) / 2) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [h1, h2, smul_smul, hexp, add_comm a₁ b₁, add_comm a₂ b₂]

/-- Polar-coordinate braiding identity:
`W (r₁ cos θ₁, r₁ sin θ₁) * W (r₂ cos θ₂, r₂ sin θ₂) =
  exp (I * r₁ * r₂ * sin (θ₂ - θ₁)) • (W (r₂ cos θ₂, r₂ sin θ₂) * W (r₁ cos θ₁, r₁ sin θ₁))`. -/
theorem polar_mul_apply_comm (W : WeylRepresentation H) (r₁ r₂ θ₁ θ₂ : ℝ) :
    W (r₁ * Real.cos θ₁, r₁ * Real.sin θ₁) * W (r₂ * Real.cos θ₂, r₂ * Real.sin θ₂) =
      Complex.exp (Complex.I * (r₁ * r₂ * Real.sin (θ₂ - θ₁))) •
        (W (r₂ * Real.cos θ₂, r₂ * Real.sin θ₂) * W (r₁ * Real.cos θ₁, r₁ * Real.sin θ₁)) := by
  rw [W.mul_apply_comm]
  congr 2
  have hsin : Real.sin (θ₂ - θ₁) = Real.cos θ₁ * Real.sin θ₂ - Real.sin θ₁ * Real.cos θ₂ := by
    rw [Real.sin_sub]; ring
  rw [hsin]
  push_cast
  ring

end WeylRepresentation

/-! ### Eigenvector Bases and Simultaneous Eigenvector Bases -/

section EigenvectorBasis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A bounded operator `T : H →L[ℂ] H` admits an eigenvector Hilbert basis if there exists an
orthonormal set `s ⊆ H` with dense linear span consisting entirely of eigenvectors of `T`. -/
@[expose] def HasEigenvectorBasis (T : H →L[ℂ] H) : Prop :=
  ∃ s : Set H,
    Orthonormal ℂ ((↑) : s → H) ∧
      (Submodule.span ℂ s).topologicalClosure = ⊤ ∧
      ∀ v ∈ s, ∃ μ : ℂ, T v = μ • v

/-- Definitional unfolding of `InnerProductSpace.HasEigenvectorBasis`. -/
theorem hasEigenvectorBasis_def (T : H →L[ℂ] H) :
    HasEigenvectorBasis T =
      (∃ s : Set H,
        Orthonormal ℂ ((↑) : s → H) ∧
          (Submodule.span ℂ s).topologicalClosure = ⊤ ∧
          ∀ v ∈ s, ∃ μ : ℂ, T v = μ • v) := rfl

/-- Characterization of `InnerProductSpace.HasEigenvectorBasis`. -/
@[simp, grind =]
theorem hasEigenvectorBasis_iff {T : H →L[ℂ] H} :
    HasEigenvectorBasis T ↔
      ∃ s : Set H,
        Orthonormal ℂ ((↑) : s → H) ∧
          (Submodule.span ℂ s).topologicalClosure = ⊤ ∧
          ∀ v ∈ s, ∃ μ : ℂ, T v = μ • v := Iff.rfl

/-- A family of operators `T : ι → H →L[ℂ] H` admits a simultaneous eigenvector basis if there
exists an orthonormal set `s ⊆ H` with dense linear span such that every `v ∈ s` is an
eigenvector of every `T i`. -/
@[expose] def HasSimultaneousEigenvectorBasis {ι : Type*} (T : ι → H →L[ℂ] H) : Prop :=
  ∃ s : Set H,
    Orthonormal ℂ ((↑) : s → H) ∧
      (Submodule.span ℂ s).topologicalClosure = ⊤ ∧
      ∀ v ∈ s, ∀ i : ι, ∃ μ : ℂ, T i v = μ • v

/-- Definitional unfolding of `InnerProductSpace.HasSimultaneousEigenvectorBasis`. -/
theorem hasSimultaneousEigenvectorBasis_def {ι : Type*} (T : ι → H →L[ℂ] H) :
    HasSimultaneousEigenvectorBasis T =
      (∃ s : Set H,
        Orthonormal ℂ ((↑) : s → H) ∧
          (Submodule.span ℂ s).topologicalClosure = ⊤ ∧
          ∀ v ∈ s, ∀ i : ι, ∃ μ : ℂ, T i v = μ • v) := rfl

/-- Characterization of `InnerProductSpace.HasSimultaneousEigenvectorBasis`. -/
@[simp, grind =]
theorem hasSimultaneousEigenvectorBasis_iff {ι : Type*} {T : ι → H →L[ℂ] H} :
    HasSimultaneousEigenvectorBasis T ↔
      ∃ s : Set H,
        Orthonormal ℂ ((↑) : s → H) ∧
          (Submodule.span ℂ s).topologicalClosure = ⊤ ∧
          ∀ v ∈ s, ∀ i : ι, ∃ μ : ℂ, T i v = μ • v := Iff.rfl

/-- A simultaneous eigenvector basis for a family `T` provides an eigenvector basis for each
operator `T i`. -/
theorem HasSimultaneousEigenvectorBasis.hasEigenvectorBasis {ι : Type*} {T : ι → H →L[ℂ] H}
    (h : HasSimultaneousEigenvectorBasis T) (i : ι) :
    HasEigenvectorBasis (T i) := by
  rcases h with ⟨s, hs_orth, hs_dense, hs_eig⟩
  exact ⟨s, hs_orth, hs_dense, fun v hv ↦ hs_eig v hv i⟩

/-- Constructing `HasEigenvectorBasis` from an arbitrary `HilbertBasis` of eigenvectors. -/
theorem HasEigenvectorBasis.of_hilbertBasis {ι : Type*} {T : H →L[ℂ] H}
    (b : HilbertBasis ι ℂ H) (hb : ∀ i : ι, ∃ μ : ℂ, T (b i) = μ • b i) :
    HasEigenvectorBasis T := by
  refine ⟨Set.range b, b.orthonormal.toSubtypeRange, ?_, ?_⟩
  · exact b.dense_span
  · rintro _ ⟨i, rfl⟩
    exact hb i

/-- Constructing `HasSimultaneousEigenvectorBasis` from an arbitrary `HilbertBasis` of
simultaneous eigenvectors. -/
theorem HasSimultaneousEigenvectorBasis.of_hilbertBasis {ι κ : Type*} {T : ι → H →L[ℂ] H}
    (b : HilbertBasis κ ℂ H) (hb : ∀ (k : κ) (i : ι), ∃ μ : ℂ, T i (b k) = μ • b k) :
    HasSimultaneousEigenvectorBasis T := by
  refine ⟨Set.range b, b.orthonormal.toSubtypeRange, b.dense_span, ?_⟩
  rintro _ ⟨k, rfl⟩ i
  exact hb k i

/-- From `HasEigenvectorBasis T` on a complete Hilbert space `H`, extract a bundled
`HilbertBasis s ℂ H` of eigenvectors of `T`. -/
theorem HasEigenvectorBasis.exists_hilbertBasis [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : HasEigenvectorBasis T) :
    ∃ (s : Set H) (b : HilbertBasis s ℂ H),
      ⇑b = ((↑) : s → H) ∧ ∀ v : s, ∃ μ : ℂ, T (b v) = μ • b v := by
  rcases hT with ⟨s, hs_orth, hs_dense, hs_eig⟩
  have hbot : (Submodule.span ℂ (Set.range ((↑) : s → H)))ᗮ = ⊥ := by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq,
      ← Submodule.topologicalClosure_eq_top_iff]
    exact hs_dense
  let b : HilbertBasis s ℂ H := HilbertBasis.mkOfOrthogonalEqBot hs_orth hbot
  refine ⟨s, b, HilbertBasis.coe_mkOfOrthogonalEqBot hs_orth hbot, fun v ↦ ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact hs_eig v.val v.property

/-- From `HasSimultaneousEigenvectorBasis T` on a complete Hilbert space `H`, extract a bundled
`HilbertBasis s ℂ H` of simultaneous eigenvectors of `T`. -/
theorem HasSimultaneousEigenvectorBasis.exists_hilbertBasis [CompleteSpace H] {ι : Type*}
    {T : ι → H →L[ℂ] H} (hT : HasSimultaneousEigenvectorBasis T) :
    ∃ (s : Set H) (b : HilbertBasis s ℂ H),
      ⇑b = ((↑) : s → H) ∧ ∀ (v : s) (i : ι), ∃ μ : ℂ, T i (b v) = μ • b v := by
  rcases hT with ⟨s, hs_orth, hs_dense, hs_eig⟩
  have hbot : (Submodule.span ℂ (Set.range ((↑) : s → H)))ᗮ = ⊥ := by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq,
      ← Submodule.topologicalClosure_eq_top_iff]
    exact hs_dense
  let b : HilbertBasis s ℂ H := HilbertBasis.mkOfOrthogonalEqBot hs_orth hbot
  refine ⟨s, b, HilbertBasis.coe_mkOfOrthogonalEqBot hs_orth hbot, fun v i ↦ ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact hs_eig v.val v.property i

end EigenvectorBasis

end InnerProductSpace

/-! ### Unitary Braiding Incompatibility (Halvorson) -/

namespace ContinuousLinearMap

open InnerProductSpace

section Braiding

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma norm_eigenvalue_eq_one_of_mem_unitary
    {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    {v : H} (hv0 : v ≠ 0) {α : ℂ} (hv : U v = α • v) : ‖α‖ = 1 := by
  have hnorm : ‖v‖ = ‖U v‖ := (norm_map_of_mem_unitary hU v).symm
  rw [hv, norm_smul] at hnorm
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have : ‖α‖ * ‖v‖ = 1 * ‖v‖ := by linarith
  exact mul_right_cancel₀ hv_pos.ne' this

private lemma norm_zeta_eq_one_of_unitary_braiding [Nontrivial H]
    {U₁ U₂ : H →L[ℂ] H} (hU₁ : U₁ ∈ unitary (H →L[ℂ] H)) (hU₂ : U₂ ∈ unitary (H →L[ℂ] H))
    {ζ : ℂ} (hbraid : U₁ * U₂ = ζ • (U₂ * U₁)) : ‖ζ‖ = 1 := by
  have hU₁₂ : U₁ * U₂ ∈ unitary (H →L[ℂ] H) := (unitary _).mul_mem hU₁ hU₂
  have hU₂₁ : U₂ * U₁ ∈ unitary (H →L[ℂ] H) := (unitary _).mul_mem hU₂ hU₁
  have h1 : ‖U₁ * U₂‖ = 1 := CStarRing.norm_of_mem_unitary hU₁₂
  have h2 : ‖U₂ * U₁‖ = 1 := CStarRing.norm_of_mem_unitary hU₂₁
  rw [hbraid, norm_smul, h2, mul_one] at h1
  exact h1

private lemma inner_eq_zero_of_unitary_eigenvectors
    {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    {v w : H} {α β : ℂ} (hv : U v = α • v) (hw : U w = β • w) (hne : α ≠ β) :
    ⟪v, w⟫_ℂ = 0 := by
  by_cases hv0 : v = 0
  · simp [hv0]
  have hα_norm : ‖α‖ = 1 := norm_eigenvalue_eq_one_of_mem_unitary hU hv0 hv
  have hα_mul : conj α * α = 1 := by
    rw [Complex.conj_mul', hα_norm, Complex.ofReal_one, one_pow]
  have heq : ⟪v, w⟫_ℂ = (conj α * β) * ⟪v, w⟫_ℂ := by
    calc
      ⟪v, w⟫_ℂ = ⟪U v, U w⟫_ℂ := (inner_map_map_of_mem_unitary hU v w).symm
      _ = ⟪α • v, β • w⟫_ℂ := by rw [hv, hw]
      _ = (conj α * β) * ⟪v, w⟫_ℂ := by
          rw [inner_smul_left, inner_smul_right]; ring
  by_contra hvw
  have hmul : conj α * β = 1 := by
    have hmul' : (1 - conj α * β) * ⟪v, w⟫_ℂ = 0 := by linear_combination heq
    rcases mul_eq_zero.mp hmul' with h0 | h0
    · exact (sub_eq_zero.mp h0).symm
    · exact absurd h0 hvw
  have hαβ : α = β := by linear_combination β * hα_mul - α * hmul
  exact hne hαβ

private lemma braiding_adjoint_right [Nontrivial H]
    {U₁ U₂ : H →L[ℂ] H} (hU₁ : U₁ ∈ unitary (H →L[ℂ] H)) (hU₂ : U₂ ∈ unitary (H →L[ℂ] H))
    {ζ : ℂ} (hbraid : U₁ * U₂ = ζ • (U₂ * U₁)) :
    U₁ * adjoint U₂ = ζ⁻¹ • (adjoint U₂ * U₁) := by
  have hζ_norm : ‖ζ‖ = 1 := norm_zeta_eq_one_of_unitary_braiding hU₁ hU₂ hbraid
  have hζ_ne : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ_norm; norm_num at hζ_norm
  have hU₂_left : adjoint U₂ * U₂ = 1 := by
    simpa [star_eq_adjoint] using Unitary.star_mul_self_of_mem hU₂
  have hU₂_right : U₂ * adjoint U₂ = 1 := by
    simpa [star_eq_adjoint] using Unitary.mul_star_self_of_mem hU₂
  calc
    U₁ * adjoint U₂ = 1 * (U₁ * adjoint U₂) := (one_mul _).symm
    _ = (adjoint U₂ * U₂) * (U₁ * adjoint U₂) := by rw [hU₂_left]
    _ = adjoint U₂ * ((U₂ * U₁) * adjoint U₂) := by simp only [mul_assoc]
    _ = adjoint U₂ * ((ζ⁻¹ • (U₁ * U₂)) * adjoint U₂) := by
        rw [hbraid, smul_smul, inv_mul_cancel₀ hζ_ne, one_smul]
    _ = ζ⁻¹ • (adjoint U₂ * (U₁ * (U₂ * adjoint U₂))) := by
        simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc]
    _ = ζ⁻¹ • (adjoint U₂ * U₁) := by rw [hU₂_right, mul_one]

/-- **Unitary braiding eigenvector exclusion** (Halvorson 2004):
if `U₁` and `U₂` are unitary operators on a complex Hilbert space `H` satisfying the braiding
relation `U₁ * U₂ = ζ • (U₂ * U₁)` with a phase `ζ` of infinite order
(`∀ k : ℕ, 0 < k → ζ ^ k ≠ 1`), and `U₁` admits an eigenvector Hilbert basis, then `U₂` admits
no nonzero eigenvectors. -/
theorem no_eigenvector_of_braiding
    {U₁ U₂ : H →L[ℂ] H} (hU₁ : U₁ ∈ unitary (H →L[ℂ] H)) (hU₂ : U₂ ∈ unitary (H →L[ℂ] H))
    {ζ : ℂ} (hbraid : U₁ * U₂ = ζ • (U₂ * U₁)) (hζ : ∀ k : ℕ, 0 < k → ζ ^ k ≠ 1)
    (hbasis : InnerProductSpace.HasEigenvectorBasis U₁) :
    ∀ (ψ : H) (μ : ℂ), ψ ≠ 0 → U₂ ψ ≠ μ • ψ := by
  intro ψ μ hψ hψ_eig
  have : Nontrivial H := ⟨⟨ψ, 0, hψ⟩⟩
  have hζ_norm : ‖ζ‖ = 1 := norm_zeta_eq_one_of_unitary_braiding hU₁ hU₂ hbraid
  have hζ_ne : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ_norm; norm_num at hζ_norm
  have hμ_norm : ‖μ‖ = 1 := norm_eigenvalue_eq_one_of_mem_unitary hU₂ hψ hψ_eig
  have hbraid_adj : U₁ * adjoint U₂ = ζ⁻¹ • (adjoint U₂ * U₁) :=
    braiding_adjoint_right hU₁ hU₂ hbraid
  have hU₂_adj : adjoint U₂ ∈ unitary (H →L[ℂ] H) := by
    simpa [star_eq_adjoint] using Unitary.star_mem hU₂
  obtain ⟨s, b, hb_coe, hb_eig⟩ := hbasis.exists_hilbertBasis
  have hb_zero : ∀ i : s, ⟪b i, ψ⟫_ℂ = 0 := by
    intro i
    obtain ⟨α, hα⟩ := hb_eig i
    let w : ℕ → H := fun n ↦ ((adjoint U₂ ^ n) (b i))
    have hw_unit : ∀ n : ℕ, ‖w n‖ = 1 := by
      intro n
      induction n with
      | zero => simp [w, b.orthonormal.norm_eq_one i]
      | succ n ih =>
        have hw_step : w (n + 1) = (adjoint U₂) (w n) := by
          simp only [w, pow_succ', mul_def, comp_apply]
        rw [hw_step, norm_map_of_mem_unitary hU₂_adj, ih]
    have hw_eig : ∀ n : ℕ, U₁ (w n) = (ζ⁻¹ ^ n * α) • w n := by
      intro n
      induction n with
      | zero => simpa [w] using hα
      | succ n ih =>
        have hstep : U₁ ((adjoint U₂) (w n)) = ζ⁻¹ • (adjoint U₂) (U₁ (w n)) := by
          have := DFunLike.congr_fun hbraid_adj (w n)
          simpa [mul_def, comp_apply, smul_apply] using this
        have hw_step : w (n + 1) = (adjoint U₂) (w n) := by
          simp only [w, pow_succ', mul_def, comp_apply]
        rw [hw_step, hstep, ih, map_smul, smul_smul, pow_succ']
        congr 1
        ring
    have hw_orth : Orthonormal ℂ w := by
      refine ⟨hw_unit, fun m n hmn ↦ ?_⟩
      wlog hlt : m < n generalizing m n with Hsym
      · have hgt : n < m := lt_of_le_of_ne (not_lt.mp hlt) hmn.symm
        rw [← inner_conj_symm, Hsym n m hmn.symm hgt, map_zero]
      have hphase_ne : ζ⁻¹ ^ m * α ≠ ζ⁻¹ ^ n * α := by
        intro heq
        have hα_norm : ‖α‖ = 1 :=
          norm_eigenvalue_eq_one_of_mem_unitary hU₁ (b.orthonormal.ne_zero i) hα
        have hα_ne : α ≠ 0 := by intro h0; rw [h0, norm_zero] at hα_norm; norm_num at hα_norm
        have hpow_eq : ζ⁻¹ ^ m = ζ⁻¹ ^ n := mul_right_cancel₀ hα_ne heq
        have hpow_m : ζ⁻¹ ^ m ≠ 0 := pow_ne_zero m (inv_ne_zero hζ_ne)
        have hdiff : ζ⁻¹ ^ (n - m) = 1 := by
          have hadd : m + (n - m) = n := Nat.add_sub_of_le hlt.le
          have hmul : ζ⁻¹ ^ m * ζ⁻¹ ^ (n - m) = ζ⁻¹ ^ m * 1 := by
            rw [← pow_add, hadd, hpow_eq, mul_one]
          exact mul_left_cancel₀ hpow_m hmul
        have hζ_pow : ζ ^ (n - m) = 1 := by
          rw [inv_pow, inv_eq_one] at hdiff
          exact hdiff
        exact hζ (n - m) (Nat.sub_pos_of_lt hlt) hζ_pow
      exact inner_eq_zero_of_unitary_eigenvectors hU₁ (hw_eig m) (hw_eig n) hphase_ne
    have hpow_U₂ : ∀ n : ℕ, (U₂ ^ n) ψ = μ ^ n • ψ := by
      intro n
      induction n with
      | zero => simp [one_def]
      | succ n ih =>
        rw [pow_succ', mul_def, comp_apply, ih, map_smul, hψ_eig, smul_smul, pow_succ]
    have hinner_n : ∀ n : ℕ, ‖⟪w n, ψ⟫_ℂ‖ = ‖⟪b i, ψ⟫_ℂ‖ := by
      intro n
      have hadj_pow : adjoint (U₂ ^ n) = adjoint U₂ ^ n := by
        induction n with
        | zero => simp [pow_zero, adjoint_one]
        | succ n ih =>
          rw [pow_succ, pow_succ', ← ih, ← star_eq_adjoint, ← star_eq_adjoint,
            ← star_eq_adjoint, star_mul]
      calc
        ‖⟪w n, ψ⟫_ℂ‖ = ‖⟪adjoint (U₂ ^ n) (b i), ψ⟫_ℂ‖ := by rw [hadj_pow]
        _ = ‖⟪b i, (U₂ ^ n) ψ⟫_ℂ‖ := by rw [adjoint_inner_left]
        _ = ‖⟪b i, μ ^ n • ψ⟫_ℂ‖ := by rw [hpow_U₂ n]
        _ = ‖μ ^ n * ⟪b i, ψ⟫_ℂ‖ := by rw [inner_smul_right]
        _ = ‖μ‖ ^ n * ‖⟪b i, ψ⟫_ℂ‖ := by rw [norm_mul, norm_pow]
        _ = ‖⟪b i, ψ⟫_ℂ‖ := by rw [hμ_norm, one_pow, one_mul]
    have hsum : Summable (fun n : ℕ ↦ ‖⟪w n, ψ⟫_ℂ‖ ^ 2) := by
      have hsum' : Summable (fun n : ℕ ↦ ‖innerSL ℂ ψ (w n)‖ ^ 2) :=
        hw_orth.summable_norm_apply_sq (innerSL ℂ ψ)
      refine hsum'.congr fun n ↦ ?_
      rw [innerSL_apply_apply, norm_inner_symm]
    have hconst : Summable (fun _ : ℕ ↦ ‖⟪b i, ψ⟫_ℂ‖ ^ 2) :=
      hsum.congr fun n ↦ by rw [hinner_n n]
    by_contra hne0
    have hpos : 0 < ‖⟪b i, ψ⟫_ℂ‖ ^ 2 := by
      have hn : 0 < ‖⟪b i, ψ⟫_ℂ‖ := norm_pos_iff.mpr hne0
      positivity
    have hfin := Finite.of_summable_const hpos hconst
    exact not_finite ℕ
  have hψ0 : ψ = 0 := by
    have hparseval := b.tsum_norm_inner_sq ψ
    simp only [hb_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      tsum_zero] at hparseval
    have hnorm0 : ‖ψ‖ = 0 := by nlinarith [norm_nonneg ψ]
    exact norm_eq_zero.mp hnorm0
  exact hψ hψ0

end Braiding

end ContinuousLinearMap

/-! ### Weyl Directional Eigenbasis Incompatibility (Halvorson) -/

namespace InnerProductSpace

namespace WeylRepresentation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma exp_I_mul_injOn_Ioo :
    Set.InjOn (fun t : ℝ ↦ Complex.exp (Complex.I * t)) (Set.Ioo (0 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ heq
  rw [Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨n, hn⟩ := heq
  have him := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
    Complex.ofReal_re, one_mul, zero_add, Complex.add_im, Complex.intCast_im,
    Complex.mul_re, Complex.intCast_re, sub_zero] at him
  have him' : t₁ = t₂ + (n : ℝ) * (2 * Real.pi) := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using him
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hdiff_gt : -(1 : ℝ) < t₁ - t₂ := by linarith [ht₁.1, ht₂.2]
  have hdiff_lt : t₁ - t₂ < 1 := by linarith [ht₁.2, ht₂.1]
  have hn_eq : t₁ - t₂ = (n : ℝ) * (2 * Real.pi) := by linarith
  have hn_zero : n = 0 := by
    by_contra hne
    rcases Int.lt_or_lt_of_ne hne with hn_neg | hn_pos
    · have hle : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn_neg
      nlinarith
    · have hge : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
      nlinarith
  rw [hn_zero, Int.cast_zero, zero_mul, add_zero] at him'
  exact him'

/-- **Halvorson's directional complementarity (single Weyl unitary vs. another ray)**:
if a single Weyl operator `W (cos θ, sin θ)` admits an eigenvector Hilbert basis and
`sin (θ' - θ) ≠ 0`, then no nonzero vector is a simultaneous eigenvector of the ray family
`fun r' : ℝ ↦ W (r' * cos θ', r' * sin θ')`. Note that no continuity assumption on `W` is
used. -/
theorem no_simultaneous_eigenvector_of_hasEigenvectorBasis (W : WeylRepresentation H) {θ θ' : ℝ}
    (hbasis : HasEigenvectorBasis (W (Real.cos θ, Real.sin θ)))
    (hsin : Real.sin (θ' - θ) ≠ 0) :
    ∀ ψ : H, ψ ≠ 0 →
      ¬ (∀ r' : ℝ, ∃ μ : ℂ, W (r' * Real.cos θ', r' * Real.sin θ') ψ = μ • ψ) := by
  intro ψ hψ hsim
  choose μ hμ using hsim
  obtain ⟨s, b, _, hb_eig⟩ := hbasis.exists_hilbertBasis
  let U : H →L[ℂ] H := W (Real.cos θ, Real.sin θ)
  have hU_mem : U ∈ unitary (H →L[ℂ] H) := W.mem_unitary (Real.cos θ) (Real.sin θ)
  let α : s → ℂ := fun i ↦ Classical.choose (hb_eig i)
  have hα : ∀ i : s, U (b i) = α i • b i := fun i ↦ Classical.choose_spec (hb_eig i)
  have hα_ne : ∀ i : s, α i ≠ 0 := by
    intro i h0
    have hnorm : ‖U (b i)‖ = ‖b i‖ := ContinuousLinearMap.norm_map_of_mem_unitary hU_mem (b i)
    rw [hα i, h0, zero_smul, norm_zero, b.orthonormal.norm_eq_one i] at hnorm
    norm_num at hnorm
  let K : Set s := {i : s | ⟪b i, ψ⟫_ℂ ≠ 0}
  have hK_count : K.Countable := by
    have hsum : Summable (fun i : s ↦ ‖⟪b i, ψ⟫_ℂ‖ ^ 2) := by
      have hsum' :=
        b.orthonormal.summable_norm_apply_sq (innerSL ℂ ψ)
      refine hsum'.congr fun i ↦ ?_
      rw [innerSL_apply_apply, norm_inner_symm]
    let g : s → NNReal := fun i ↦ ⟨‖⟪b i, ψ⟫_ℂ‖ ^ 2, sq_nonneg _⟩
    have hg_sum : Summable g := by
      rw [← NNReal.summable_coe]
      exact hsum
    have hg_count : (Function.support g).Countable := hg_sum.countable_support_nnreal
    refine hg_count.mono fun i hi ↦ ?_
    rw [Set.mem_ofPred_eq] at hi
    rw [Function.mem_support, ne_eq, ← NNReal.coe_inj, NNReal.coe_zero]
    change ‖⟪b i, ψ⟫_ℂ‖ ^ 2 ≠ 0
    have : 0 < ‖⟪b i, ψ⟫_ℂ‖ := norm_pos_iff.mpr hi
    positivity
  let f : s × s → ℂ := fun p ↦ α p.2 * (α p.1)⁻¹
  let S : Set ℂ := f '' (K ×ˢ K)
  have hS_count : S.Countable := (hK_count.prod hK_count).image f
  have h_in_S : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      Complex.exp (Complex.I * t) ∈ S := by
    intro t _ht
    let r' : ℝ := t / Real.sin (θ' - θ)
    let V : H →L[ℂ] H := W (r' * Real.cos θ', r' * Real.sin θ')
    have hV_mem : V ∈ unitary (H →L[ℂ] H) :=
      W.mem_unitary (r' * Real.cos θ') (r' * Real.sin θ')
    have hVψ : V ψ = μ r' • ψ := hμ r'
    have hμ_ne : μ r' ≠ 0 := by
      intro h0
      have hnorm : ‖V ψ‖ = ‖ψ‖ := ContinuousLinearMap.norm_map_of_mem_unitary hV_mem ψ
      rw [hVψ, h0, zero_smul, norm_zero] at hnorm
      exact hψ (norm_eq_zero.mp hnorm.symm)
    have hbraid : U * V = Complex.exp (Complex.I * t) • (V * U) := by
      have hpol := W.polar_mul_apply_comm 1 r' θ θ'
      have harg : (1 : ℝ) * r' * Real.sin (θ' - θ) = t := by
        rw [one_mul, div_mul_cancel₀ _ hsin]
      rw [one_mul, one_mul] at hpol
      have harg_c : ((1 : ℝ) : ℂ) * r' * Real.sin (θ' - θ) = (t : ℂ) := by
        exact_mod_cast harg
      rw [harg_c] at hpol
      exact hpol
    have hVψ_ne : V ψ ≠ 0 := by
      rw [hVψ]
      exact smul_ne_zero hμ_ne hψ
    have hparseval : ∑' j : s, ‖⟪b j, V ψ⟫_ℂ‖ ^ 2 = ‖V ψ‖ ^ 2 :=
      b.tsum_norm_inner_sq (V ψ)
    have hex_j : ∃ j : s, ⟪b j, V ψ⟫_ℂ ≠ 0 := by
      by_contra h_all
      push Not at h_all
      simp only [h_all, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        tsum_zero] at hparseval
      have hnorm0 : ‖V ψ‖ = 0 := by nlinarith [norm_nonneg (V ψ)]
      exact hVψ_ne (norm_eq_zero.mp hnorm0)
    obtain ⟨j, hj_ne⟩ := hex_j
    have hj_K : j ∈ K := by
      intro hj0
      apply hj_ne
      rw [hVψ, inner_smul_right, hj0, mul_zero]
    let φ : H →L[ℂ] ℂ := (innerSL ℂ (b j)).comp V
    have hhasSum : HasSum (fun i : s ↦ b.repr ψ i * φ (b i)) (φ ψ) := by
      have hrepr : HasSum (fun i : s ↦ b.repr ψ i • b i) ψ := b.hasSum_repr ψ
      have hmap : HasSum (fun i : s ↦ φ (b.repr ψ i • b i)) (φ ψ) := φ.hasSum hrepr
      refine hmap.congr_fun fun i ↦ ?_
      rw [map_smul, smul_eq_mul]
    have hφψ_ne : φ ψ ≠ 0 := by
      simpa [φ, ContinuousLinearMap.comp_apply, innerSL_apply_apply] using hj_ne
    have hex_i : ∃ i : s, b.repr ψ i * φ (b i) ≠ 0 := by
      by_contra h_all
      push Not at h_all
      have hzero : HasSum (fun _ : s ↦ (0 : ℂ)) (φ ψ) :=
        hhasSum.congr_fun fun i ↦ (h_all i).symm
      exact hφψ_ne (HasSum.unique hzero hasSum_zero)
    obtain ⟨i, hi_ne⟩ := hex_i
    have hi_K : i ∈ K := by
      have hrepr_ne : b.repr ψ i ≠ 0 := left_ne_zero_of_mul hi_ne
      rwa [b.repr_apply_apply] at hrepr_ne
    have hVbi_ne : ⟪b j, V (b i)⟫_ℂ ≠ 0 := by
      have := right_ne_zero_of_mul hi_ne
      simpa [φ, ContinuousLinearMap.comp_apply, innerSL_apply_apply] using this
    have hUVbi : U (V (b i)) = (Complex.exp (Complex.I * t) * α i) • V (b i) := by
      calc
        U (V (b i)) = (U * V) (b i) := by rfl
        _ = (Complex.exp (Complex.I * t) • (V * U)) (b i) := by rw [hbraid]
        _ = Complex.exp (Complex.I * t) • V (U (b i)) := rfl
        _ = Complex.exp (Complex.I * t) • V (α i • b i) := by rw [hα i]
        _ = Complex.exp (Complex.I * t) • (α i • V (b i)) := by rw [map_smul]
        _ = (Complex.exp (Complex.I * t) * α i) • V (b i) := by rw [smul_smul]
    have heq_eig : α j = Complex.exp (Complex.I * t) * α i := by
      by_contra hne
      have horth : ⟪b j, V (b i)⟫_ℂ = 0 := by
        have hbj_norm : ‖α j‖ = 1 := by
          have hn : ‖U (b j)‖ = ‖b j‖ :=
            ContinuousLinearMap.norm_map_of_mem_unitary hU_mem (b j)
          rw [hα j, norm_smul, b.orthonormal.norm_eq_one j, mul_one] at hn
          exact hn
        have hαj_mul : conj (α j) * α j = 1 := by
          rw [Complex.conj_mul', hbj_norm, Complex.ofReal_one, one_pow]
        have hinner : ⟪b j, V (b i)⟫_ℂ =
            (conj (α j) * (Complex.exp (Complex.I * t) * α i)) * ⟪b j, V (b i)⟫_ℂ := by
          calc
            ⟪b j, V (b i)⟫_ℂ = ⟪U (b j), U (V (b i))⟫_ℂ :=
              (ContinuousLinearMap.inner_map_map_of_mem_unitary hU_mem _ _).symm
            _ = ⟪α j • b j, (Complex.exp (Complex.I * t) * α i) • V (b i)⟫_ℂ := by
                rw [hα j, hUVbi]
            _ = (conj (α j) * (Complex.exp (Complex.I * t) * α i)) * ⟪b j, V (b i)⟫_ℂ := by
                rw [inner_smul_left, inner_smul_right]; ring
        by_contra hnz
        have hmul : conj (α j) * (Complex.exp (Complex.I * t) * α i) = 1 := by
          have hmul' :
              (1 - conj (α j) * (Complex.exp (Complex.I * t) * α i)) * ⟪b j, V (b i)⟫_ℂ = 0 := by
            linear_combination hinner
          rcases mul_eq_zero.mp hmul' with h0 | h0
          · exact (sub_eq_zero.mp h0).symm
          · exact absurd h0 hnz
        have hsame : α j = Complex.exp (Complex.I * t) * α i := by
          linear_combination (Complex.exp (Complex.I * t) * α i) * hαj_mul - α j * hmul
        exact hne hsame
      exact hVbi_ne horth
    refine ⟨(i, j), ⟨hi_K, hj_K⟩, ?_⟩
    change α j * (α i)⁻¹ = Complex.exp (Complex.I * t)
    rw [heq_eig, mul_assoc, mul_inv_cancel₀ (hα_ne i), mul_one]
  have hIoo_count : (Set.Ioo (0 : ℝ) 1).Countable := by
    refine Set.countable_of_injective_of_countable_image exp_I_mul_injOn_Ioo ?_
    exact hS_count.mono fun z hz ↦ by
      rcases hz with ⟨t, ht, rfl⟩
      exact h_in_S t ht
  have h_lt : (0 : ℝ) < 1 := zero_lt_one
  have hIoo_uncount : ¬ (Set.Ioo (0 : ℝ) 1).Countable := by
    rw [Cardinal.Real.Ioo_countable_iff]
    linarith
  exact hIoo_uncount hIoo_count

/-- **Halvorson's directional complementarity (irrational angle condition)**:
if `W (cos θ, sin θ)` admits an eigenvector Hilbert basis and `sin (θ' - θ) / (2 * π)` is
irrational, then `W (cos θ', sin θ')` admits no nonzero eigenvectors at all. -/
theorem no_eigenvector_of_hasEigenvectorBasis_of_irrational (W : WeylRepresentation H) {θ θ' : ℝ}
    (hbasis : HasEigenvectorBasis (W (Real.cos θ, Real.sin θ)))
    (hirr : Irrational (Real.sin (θ' - θ) / (2 * Real.pi))) :
    ∀ (ψ : H) (μ : ℂ), ψ ≠ 0 → W (Real.cos θ', Real.sin θ') ψ ≠ μ • ψ := by
  have hbraid : W (Real.cos θ, Real.sin θ) * W (Real.cos θ', Real.sin θ') =
      Complex.exp (Complex.I * Real.sin (θ' - θ)) •
        (W (Real.cos θ', Real.sin θ') * W (Real.cos θ, Real.sin θ)) := by
    simpa [one_mul] using W.polar_mul_apply_comm 1 1 θ θ'
  have hζ : ∀ k : ℕ, 0 < k → (Complex.exp (Complex.I * Real.sin (θ' - θ))) ^ k ≠ 1 := by
    intro k hk hpow
    rw [← Complex.exp_natCast_mul, Complex.exp_eq_one_iff] at hpow
    obtain ⟨n, hn⟩ := hpow
    have him := congrArg Complex.im hn
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
      Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im, Complex.ofReal_re, one_mul,
      zero_add, Complex.intCast_im, Complex.intCast_re, Complex.mul_re] at him
    have him' : (k : ℝ) * Real.sin (θ' - θ) = (n : ℝ) * (2 * Real.pi) := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using him
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity [Real.pi_pos]
    have hrat : Real.sin (θ' - θ) / (2 * Real.pi) = ((n : ℤ) : ℝ) / ((k : ℤ) : ℝ) := by
      rw [div_eq_div_iff hpi_ne (by exact_mod_cast hk.ne')]
      push_cast
      linarith
    exact hirr.ne_rational n k hrat
  exact ContinuousLinearMap.no_eigenvector_of_braiding
    (W.mem_unitary (Real.cos θ) (Real.sin θ))
    (W.mem_unitary (Real.cos θ') (Real.sin θ'))
    hbraid hζ hbasis

/-- **Halvorson's directional complementarity (simultaneous ray eigenbasis)**:
if a ray family `fun r : ℝ ↦ W (r * cos θ, r * sin θ)` admits a simultaneous eigenvector Hilbert
basis, then for every `θ'` with `sin (θ' - θ) ≠ 0` and every `r' ≠ 0`, the single operator
`W (r' * cos θ', r' * sin θ')` admits no nonzero eigenvectors. -/
theorem no_eigenvector_of_hasSimultaneousEigenvectorBasis (W : WeylRepresentation H) {θ θ' r' : ℝ}
    (hbasis : HasSimultaneousEigenvectorBasis (fun r : ℝ ↦ W (r * Real.cos θ, r * Real.sin θ)))
    (hsin : Real.sin (θ' - θ) ≠ 0) (hr' : r' ≠ 0) :
    ∀ (ψ : H) (μ : ℂ), ψ ≠ 0 → W (r' * Real.cos θ', r' * Real.sin θ') ψ ≠ μ • ψ := by
  let r : ℝ := (r' * Real.sin (θ' - θ))⁻¹
  have hbasis_r : HasEigenvectorBasis (W (r * Real.cos θ, r * Real.sin θ)) :=
    hbasis.hasEigenvectorBasis r
  have hbraid : W (r * Real.cos θ, r * Real.sin θ) * W (r' * Real.cos θ', r' * Real.sin θ') =
      Complex.exp Complex.I •
        (W (r' * Real.cos θ', r' * Real.sin θ') * W (r * Real.cos θ, r * Real.sin θ)) := by
    have hpol := W.polar_mul_apply_comm r r' θ θ'
    have hmul : r * r' * Real.sin (θ' - θ) = 1 := by
      simp only [r]
      have hne : r' * Real.sin (θ' - θ) ≠ 0 := mul_ne_zero hr' hsin
      rw [mul_assoc, inv_mul_cancel₀ hne]
    have hmul_c : (r : ℂ) * r' * Real.sin (θ' - θ) = (1 : ℂ) := by
      exact_mod_cast hmul
    rw [hmul_c, mul_one] at hpol
    exact hpol
  have hζ : ∀ k : ℕ, 0 < k → (Complex.exp Complex.I) ^ k ≠ 1 := by
    intro k hk hpow
    rw [← Complex.exp_natCast_mul, Complex.exp_eq_one_iff] at hpow
    obtain ⟨n, hn⟩ := hpow
    have him := congrArg Complex.im hn
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, zero_mul, sub_zero, add_zero, Complex.intCast_im,
      Complex.intCast_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at him
    have him' : (k : ℝ) = (n : ℝ) * (2 * Real.pi) := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using him
    have hn_ne : n ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero, zero_mul] at him'
      have hk0 : (k : ℝ) = 0 := him'
      exact hk.ne' (Nat.cast_eq_zero.mp hk0)
    have hpi_rat : Real.pi = ((k : ℤ) : ℝ) / ((2 * n : ℤ) : ℝ) := by
      have h2n : ((2 * n : ℤ) : ℝ) ≠ 0 := by
        push_cast
        exact mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hn_ne)
      rw [eq_div_iff h2n]
      push_cast
      linarith
    exact irrational_pi.ne_rational k (2 * n) hpi_rat
  exact ContinuousLinearMap.no_eigenvector_of_braiding
    (W.mem_unitary (r * Real.cos θ) (r * Real.sin θ))
    (W.mem_unitary (r' * Real.cos θ') (r' * Real.sin θ'))
    hbraid hζ hbasis_r

end WeylRepresentation

/-! ### Position and Momentum Weyl Representations on $\ell^2(\mathbb{R})$ -/

section PositionMomentum

private lemma two_pos_toReal : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num

private lemma memℓp_two_shift_phase (f : lp (fun _ : ℝ ↦ ℂ) 2) (c : ℝ → ℂ)
    (hc : ∀ y : ℝ, ‖c y‖ = 1) (b : ℝ) : Memℓp (fun y : ℝ ↦ c y * f (y - b)) 2 := by
  rw [memℓp_gen_iff two_pos_toReal]
  have hf_sum : Summable (fun y : ℝ ↦ ‖f y‖ ^ (2 : ℝ≥0∞).toReal) :=
    (lp.memℓp f).summable two_pos_toReal
  have heq : (fun y : ℝ ↦ ‖c y * f (y - b)‖ ^ (2 : ℝ≥0∞).toReal) =
      (fun y : ℝ ↦ ‖f (y - b)‖ ^ (2 : ℝ≥0∞).toReal) := by
    ext y
    rw [norm_mul, hc y, one_mul]
  rw [heq]
  exact ((Equiv.subRight b).summable_iff).mpr hf_sum

private lemma norm_shift_phase_eq (f : lp (fun _ : ℝ ↦ ℂ) 2) (c : ℝ → ℂ)
    (hc : ∀ y : ℝ, ‖c y‖ = 1) (b : ℝ) (hf_mem : Memℓp (fun y : ℝ ↦ c y * f (y - b)) 2) :
    ‖(⟨fun y : ℝ ↦ c y * f (y - b), hf_mem⟩ : lp (fun _ : ℝ ↦ ℂ) 2)‖ = ‖f‖ := by
  rw [lp.norm_eq_tsum_rpow two_pos_toReal, lp.norm_eq_tsum_rpow two_pos_toReal]
  congr 1
  have heq : (fun y : ℝ ↦ ‖c y * f (y - b)‖ ^ (2 : ℝ≥0∞).toReal) =
      (fun y : ℝ ↦ ‖f (y - b)‖ ^ (2 : ℝ≥0∞).toReal) := by
    ext y
    rw [norm_mul, hc y, one_mul]
  calc
    ∑' y : ℝ, ‖(⟨fun y : ℝ ↦ c y * f (y - b), hf_mem⟩ : lp (fun _ : ℝ ↦ ℂ) 2) y‖ ^
        (2 : ℝ≥0∞).toReal
        = ∑' y : ℝ, ‖c y * f (y - b)‖ ^ (2 : ℝ≥0∞).toReal := rfl
    _ = ∑' y : ℝ, ‖f (y - b)‖ ^ (2 : ℝ≥0∞).toReal := by rw [heq]
    _ = ∑' y : ℝ, ‖f y‖ ^ (2 : ℝ≥0∞).toReal := (Equiv.subRight b).tsum_eq (fun y ↦ ‖f y‖ ^ _)

private def unitaryPhaseShiftLIE (c : ℝ → ℂ) (hc : ∀ y : ℝ, ‖c y‖ = 1) (b : ℝ) :
    lp (fun _ : ℝ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℝ ↦ ℂ) 2 where
  toFun f := ⟨fun y : ℝ ↦ c y * f (y - b), memℓp_two_shift_phase f c hc b⟩
  invFun f := ⟨fun y : ℝ ↦ (c (y + b))⁻¹ * f (y + b), by
    have hc_inv : ∀ y : ℝ, ‖(c (y + b))⁻¹‖ = 1 := fun y ↦ by rw [norm_inv, hc, inv_one]
    have hmem : Memℓp (fun y : ℝ ↦ (c (y + b))⁻¹ * f (y - -b)) 2 :=
      memℓp_two_shift_phase f (fun y ↦ (c (y + b))⁻¹) hc_inv (-b)
    change Memℓp (fun y : ℝ ↦ (c (y + b))⁻¹ * f (y + b)) 2
    simpa only [sub_neg_eq_add] using hmem⟩
  map_add' f g := by
    ext y
    change c y * (f (y - b) + g (y - b)) = c y * f (y - b) + c y * g (y - b)
    ring
  map_smul' r f := by
    ext y
    change c y * (r * f (y - b)) = r * (c y * f (y - b))
    ring
  left_inv f := by
    ext y
    have hc_ne : c (y + b) ≠ 0 := by
      intro h0
      have := hc (y + b)
      rw [h0, norm_zero] at this
      norm_num at this
    change (c (y + b))⁻¹ * (c (y + b) * f (y + b - b)) = f y
    rw [add_sub_cancel_right, inv_mul_cancel_left₀ hc_ne]
  right_inv f := by
    ext y
    have hc_ne : c y ≠ 0 := by
      intro h0
      have := hc y
      rw [h0, norm_zero] at this
      norm_num at this
    change c y * ((c (y - b + b))⁻¹ * f (y - b + b)) = f y
    rw [sub_add_cancel, mul_inv_cancel_left₀ hc_ne]
  norm_map' f := norm_shift_phase_eq f c hc b (memℓp_two_shift_phase f c hc b)

private lemma unitaryPhaseShiftLIE_apply (c : ℝ → ℂ) (hc : ∀ y : ℝ, ‖c y‖ = 1) (b : ℝ)
    (f : lp (fun _ : ℝ ↦ ℂ) 2) (y : ℝ) :
    unitaryPhaseShiftLIE c hc b f y = c y * f (y - b) := rfl

private lemma unitaryPhaseShiftLIE_single (c : ℝ → ℂ) (hc : ∀ y : ℝ, ‖c y‖ = 1) (b x : ℝ)
    (a : ℂ) :
    unitaryPhaseShiftLIE c hc b (lp.single 2 x a) =
      (c (x + b)) • lp.single 2 (x + b) a := by
  ext y
  rw [unitaryPhaseShiftLIE_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply,
    lp.single_apply]
  by_cases hy : y = x + b
  · subst hy
    simp [add_sub_cancel_right]
  · have hy' : y - b ≠ x := fun h ↦ hy (by linarith)
    simp [Pi.single_eq_of_ne hy, Pi.single_eq_of_ne hy']

private lemma norm_exp_I_mul_real (t : ℝ) : ‖Complex.exp (Complex.I * t)‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I t

private def positionLIE (a b : ℝ) : lp (fun _ : ℝ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℝ ↦ ℂ) 2 :=
  unitaryPhaseShiftLIE (fun y : ℝ ↦ Complex.exp (Complex.I * ((a * (y - b) + a * b / 2 : ℝ))))
    (fun _ ↦ norm_exp_I_mul_real _) b

private lemma positionLIE_single (a b x : ℝ) (z : ℂ) :
    positionLIE a b (lp.single 2 x z) =
      Complex.exp (Complex.I * ((a : ℂ) * x + (a : ℂ) * b / 2)) • lp.single 2 (x + b) z := by
  dsimp [positionLIE]
  rw [unitaryPhaseShiftLIE_single]
  congr 1
  congr 1
  push_cast
  ring

private lemma unitary_toCLM_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (e : E ≃ₗᵢ[ℂ] E) :
    e.toContinuousLinearEquiv.toContinuousLinearMap ∈ unitary (E →L[ℂ] E) := by
  rw [← Unitary.coe_symm_linearIsometryEquiv_apply]
  exact (Unitary.linearIsometryEquiv.symm e).property

/-- **Halvorson's position Weyl representation** on $\ell^2(\mathbb{R}, \mathbb{C})$:
`positionWeyl (a, b)` acts on basis vectors `lp.single 2 x 1` by
`exp (I * (a * x + a * b / 2)) • lp.single 2 (x + b) 1`. -/
def positionWeyl : WeylRepresentation (lp (fun _ : ℝ ↦ ℂ) 2) where
  toFun p :=
    (unitaryPhaseShiftLIE
      (fun y : ℝ ↦ Complex.exp (Complex.I * ((p.1 * (y - p.2) + p.1 * p.2 / 2 : ℝ))))
      (fun _ ↦ norm_exp_I_mul_real _) p.2).toContinuousLinearEquiv.toContinuousLinearMap
  unitary_toFun a b := unitary_toCLM_mem (positionLIE a b)
  ccr a₁ a₂ b₁ b₂ := by
    refine lp.ext_continuousLinearMap ENNReal.ofNat_ne_top fun x ↦ ?_
    ext1
    change (((positionLIE a₁ a₂).toContinuousLinearEquiv.toContinuousLinearMap *
        (positionLIE b₁ b₂).toContinuousLinearEquiv.toContinuousLinearMap)
          (lp.single 2 x (1 : ℂ))) =
      (Complex.exp (Complex.I * ((a₁ : ℂ) * b₂ - a₂ * b₁) / 2) •
        (positionLIE (a₁ + b₁) (a₂ + b₂)).toContinuousLinearEquiv.toContinuousLinearMap)
          (lp.single 2 x (1 : ℂ))
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply]
    change positionLIE a₁ a₂ (positionLIE b₁ b₂ (lp.single 2 x (1 : ℂ))) =
      Complex.exp (Complex.I * ((a₁ : ℂ) * b₂ - a₂ * b₁) / 2) •
        positionLIE (a₁ + b₁) (a₂ + b₂) (lp.single 2 x (1 : ℂ))
    rw [positionLIE_single b₁ b₂ x 1, map_smul, positionLIE_single a₁ a₂ (x + b₂) 1,
      positionLIE_single (a₁ + b₁) (a₂ + b₂) x 1, smul_smul, smul_smul, add_assoc x b₂ a₂,
      add_comm b₂ a₂, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- Action of `positionWeyl` on an arbitrary `f : lp (fun _ : ℝ ↦ ℂ) 2` at coordinate `y`. -/
@[simp, grind =]
theorem positionWeyl_apply (a b : ℝ) (f : lp (fun _ : ℝ ↦ ℂ) 2) (y : ℝ) :
    positionWeyl (a, b) f y =
      Complex.exp (Complex.I * ((a * (y - b) + a * b / 2 : ℝ))) * f (y - b) := by
  change positionLIE a b f y = _
  rfl

/-- Action of `positionWeyl` on a canonical basis vector `lp.single 2 x 1`. -/
@[simp, grind =]
theorem positionWeyl_apply_single (a b x : ℝ) :
    positionWeyl (a, b) (lp.single 2 x (1 : ℂ)) =
      Complex.exp (Complex.I * ((a : ℂ) * x + (a : ℂ) * b / 2)) •
        lp.single 2 (x + b) (1 : ℂ) := by
  change positionLIE a b (lp.single 2 x (1 : ℂ)) = _
  exact positionLIE_single a b x 1

/-- The position Weyl operators `fun a : ℝ ↦ positionWeyl (a, 0)` admit a simultaneous
eigenvector Hilbert basis in $\ell^2(\mathbb{R}, \mathbb{C})$, namely
`{lp.single 2 x 1 | x : ℝ}`. -/
theorem positionWeyl_hasSimultaneousEigenvectorBasis :
    HasSimultaneousEigenvectorBasis (fun a : ℝ ↦ positionWeyl (a, 0)) := by
  let b : HilbertBasis ℝ ℂ (lp (fun _ : ℝ ↦ ℂ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  refine HasSimultaneousEigenvectorBasis.of_hilbertBasis b fun x a ↦ ?_
  have hbx : b x = lp.single 2 x (1 : ℂ) := (b.repr_symm_single x).symm
  refine ⟨Complex.exp (Complex.I * ((a : ℂ) * x)), ?_⟩
  rw [hbx, positionWeyl_apply_single]
  simp [add_zero]

private def momentumLIE (a b : ℝ) : lp (fun _ : ℝ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℝ ↦ ℂ) 2 :=
  unitaryPhaseShiftLIE (fun q : ℝ ↦ Complex.exp (Complex.I * ((b * (q + a) - a * b / 2 : ℝ))))
    (fun _ ↦ norm_exp_I_mul_real _) (-a)

private lemma momentumLIE_single (a b p : ℝ) (z : ℂ) :
    momentumLIE a b (lp.single 2 p z) =
      Complex.exp (Complex.I * ((b : ℂ) * p - (a : ℂ) * b / 2)) • lp.single 2 (p - a) z := by
  dsimp [momentumLIE]
  rw [unitaryPhaseShiftLIE_single]
  simp only [← sub_eq_add_neg]
  congr 1
  congr 1
  push_cast
  ring

/-- **Halvorson's momentum Weyl representation** on $\ell^2(\mathbb{R}, \mathbb{C})$:
`momentumWeyl (a, b)` acts on basis vectors `lp.single 2 p 1` by
`exp (I * (b * p - a * b / 2)) • lp.single 2 (p - a) 1`. -/
def momentumWeyl : WeylRepresentation (lp (fun _ : ℝ ↦ ℂ) 2) where
  toFun p :=
    (unitaryPhaseShiftLIE
      (fun q : ℝ ↦ Complex.exp (Complex.I * ((p.2 * (q + p.1) - p.1 * p.2 / 2 : ℝ))))
      (fun _ ↦ norm_exp_I_mul_real _) (-p.1)).toContinuousLinearEquiv.toContinuousLinearMap
  unitary_toFun a b := unitary_toCLM_mem (momentumLIE a b)
  ccr a₁ a₂ b₁ b₂ := by
    refine lp.ext_continuousLinearMap ENNReal.ofNat_ne_top fun p ↦ ?_
    ext1
    change (((momentumLIE a₁ a₂).toContinuousLinearEquiv.toContinuousLinearMap *
        (momentumLIE b₁ b₂).toContinuousLinearEquiv.toContinuousLinearMap)
          (lp.single 2 p (1 : ℂ))) =
      (Complex.exp (Complex.I * ((a₁ : ℂ) * b₂ - a₂ * b₁) / 2) •
        (momentumLIE (a₁ + b₁) (a₂ + b₂)).toContinuousLinearEquiv.toContinuousLinearMap)
          (lp.single 2 p (1 : ℂ))
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply]
    change momentumLIE a₁ a₂ (momentumLIE b₁ b₂ (lp.single 2 p (1 : ℂ))) =
      Complex.exp (Complex.I * ((a₁ : ℂ) * b₂ - a₂ * b₁) / 2) •
        momentumLIE (a₁ + b₁) (a₂ + b₂) (lp.single 2 p (1 : ℂ))
    rw [momentumLIE_single b₁ b₂ p 1, map_smul, momentumLIE_single a₁ a₂ (p - b₁) 1,
      momentumLIE_single (a₁ + b₁) (a₂ + b₂) p 1, smul_smul, smul_smul, sub_sub,
      add_comm b₁ a₁, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- Action of `momentumWeyl` on an arbitrary `f : lp (fun _ : ℝ ↦ ℂ) 2` at coordinate `q`. -/
@[simp, grind =]
theorem momentumWeyl_apply (a b : ℝ) (f : lp (fun _ : ℝ ↦ ℂ) 2) (q : ℝ) :
    momentumWeyl (a, b) f q =
      Complex.exp (Complex.I * ((b * (q + a) - a * b / 2 : ℝ))) * f (q + a) := by
  change momentumLIE a b f q = _
  change Complex.exp (Complex.I * ((b * (q + a) - a * b / 2 : ℝ))) * f (q - -a) = _
  rw [sub_neg_eq_add]

/-- Action of `momentumWeyl` on a canonical basis vector `lp.single 2 p 1`. -/
@[simp, grind =]
theorem momentumWeyl_apply_single (a b p : ℝ) :
    momentumWeyl (a, b) (lp.single 2 p (1 : ℂ)) =
      Complex.exp (Complex.I * ((b : ℂ) * p - (a : ℂ) * b / 2)) •
        lp.single 2 (p - a) (1 : ℂ) := by
  change momentumLIE a b (lp.single 2 p (1 : ℂ)) = _
  exact momentumLIE_single a b p 1

/-- The momentum Weyl operators `fun b : ℝ ↦ momentumWeyl (0, b)` admit a simultaneous
eigenvector Hilbert basis in $\ell^2(\mathbb{R}, \mathbb{C})$, namely
`{lp.single 2 p 1 | p : ℝ}`. -/
theorem momentumWeyl_hasSimultaneousEigenvectorBasis :
    HasSimultaneousEigenvectorBasis (fun b : ℝ ↦ momentumWeyl (0, b)) := by
  let e : HilbertBasis ℝ ℂ (lp (fun _ : ℝ ↦ ℂ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  refine HasSimultaneousEigenvectorBasis.of_hilbertBasis e fun p b ↦ ?_
  have hep : e p = lp.single 2 p (1 : ℂ) := (e.repr_symm_single p).symm
  refine ⟨Complex.exp (Complex.I * ((b : ℂ) * p)), ?_⟩
  rw [hep, momentumWeyl_apply_single]
  simp [sub_zero]

end PositionMomentum

end InnerProductSpace
