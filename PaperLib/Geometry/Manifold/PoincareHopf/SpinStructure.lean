module

public import PaperLib.Geometry.Manifold.PoincareHopf.DiskIndex
public import PaperLib.Topology.Circle.MapDegree
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Topology.Circle.Loop

import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FreeLoop.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
import TauCeti.Topology.Circle.Degree
import TauCeti.Topology.Circle.FreeLoop

/-!
# 2D Spin Structures, Relative Windings, Quadratic Refinements, and the Arf Invariant

Develops the geometric and algebraic foundations of two-dimensional spin structures:

1. **Oriented 2D relative winding and singularity crossings (`PaperLib.PoincareHopf`)**:
   - `PaperLib.PoincareHopf.orientedUnitRatio`: canonical `Circle`-valued oriented unit ratio
     measuring the rotation angle from `u` to `v` in an oriented 2D real inner product space
     `(V, ω)`, with `@[simp]` calculus (`orientedUnitRatio_self`, `orientedUnitRatio_neg_left`,
     `orientedUnitRatio_neg_right`, `orientedUnitRatio_mul`, `orientedUnitRatio_inv`).
   - `PaperLib.PoincareHopf.relativeWinding`: relative winding number of a nowhere-vanishing planar
     vector field `X : C(Circle, ℂ)` with respect to the nonzero tangent field `γ' : C(Circle, ℂ)`,
     and the continuous angle-lift increment `α (2 * π) - α 0 = 2 * π * relativeWinding γ' X`.
   - `PaperLib.PoincareHopf.relativeWinding_reverse`,
     `PaperLib.PoincareHopf.relativeWinding_concat`,
     `PaperLib.PoincareHopf.relativeWinding_smoothCrossing`,
     `PaperLib.PoincareHopf.loopSpinSign_add`: behavior under loop reversal, concatenation, and
     crossing resolution (flipping `∏ (-1)^(1 + wind)` by `-1`).
   - `PaperLib.PoincareHopf.relativeWinding_across_singularity`,
     `PaperLib.PoincareHopf.relativeWinding_across_singularity_disk`: jump by `±k` across an
     isolated zero of index `k`, implying invariance of `(-1 : ℤ) ^ (relativeWinding ...).natAbs`
     and parity across even-index singularities.

2. **Spin quadratic refinements on `ZMod 2`-alternating spaces, `H^1` torsor, and Arf invariant
   (`PaperLib.SpinStructure`)**:
   - `PaperLib.SpinStructure.QuadraticRefinement`: quadratic refinements `q : H → ZMod 2` of an
     alternating bilinear form `B` over `ZMod 2`, with `AddTorsor (H →ₗ[ZMod 2] ZMod 2)` structure
     and cardinality `2 ^ (2 * g)`.
   - `PaperLib.SpinStructure.spinHomologyMatrix` and `PaperLib.SpinStructure.spinPairingMatrix`:
     pairing matrices with entries `(-1 : R) ^ (η ξ).val`, row orthogonality,
     `A * Aᵀ = (Fintype.card H : R) • 1`, and explicit inversion when `IsUnit (2 : R)`.
   - `PaperLib.SpinStructure.arfGaussSum`, `PaperLib.SpinStructure.arfInvariant`: Gauss sum square
     identity `(arfGaussSum η) ^ 2 = Fintype.card H` and `arfInvariant R g η ∈ {1, -1}`.
   - `PaperLib.SpinStructure.torusSymplecticForm`: instantiation on `(ZMod 2) × (ZMod 2)` with the
     four torus spin structures (`P/P`, `P/AP`, `AP/P`, `AP/AP`), pairing matrix, and Arf
     invariants.

## References

* Sri Tata, *Rank-$N$ Dimer Models on Surfaces*, arXiv:2408.12066 (2024) (source licensed under
  CC BY 4.0).
-/

public section

/-! ### Part 1: Oriented 2D relative winding and singularity crossings -/

namespace PaperLib.PoincareHopf

noncomputable section

open Bundle Metric Module Real Set TauCeti TauCeti.Manifold TopologicalSpace Topology
open scoped ComplexConjugate Manifold RealInnerProductSpace Topology unitInterval

section OrientedUnitRatio

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Canonical element of `Circle` measuring the oriented rotation angle from `u` to `v` in a
2-dimensional oriented real inner product space `(V, ω)`. -/
def orientedUnitRatio (ω : Orientation ℝ V (Fin 2)) (hV : Module.finrank ℝ V = 2)
    (u v : V) (hu : u ≠ 0) (hv : v ≠ 0) : Circle :=
  let _ : Fact (Module.finrank ℝ V = 2) := ⟨hV⟩
  ⟨((‖u‖ * ‖v‖)⁻¹ : ℝ) • ω.kahler u v, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ω.norm_kahler,
      inv_mul_cancel₀ (mul_ne_zero (norm_ne_zero_iff.2 hu) (norm_ne_zero_iff.2 hv))])⟩

/-- Definitional unfolding of `PaperLib.PoincareHopf.orientedUnitRatio`. -/
theorem orientedUnitRatio_def (ω : Orientation ℝ V (Fin 2)) (hV : Module.finrank ℝ V = 2)
    (u v : V) (hu : u ≠ 0) (hv : v ≠ 0) :
    orientedUnitRatio ω hV u v hu hv =
      let _ : Fact (Module.finrank ℝ V = 2) := ⟨hV⟩
      ⟨((‖u‖ * ‖v‖)⁻¹ : ℝ) • ω.kahler u v, mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), ω.norm_kahler,
          inv_mul_cancel₀ (mul_ne_zero (norm_ne_zero_iff.2 hu) (norm_ne_zero_iff.2 hv))])⟩ :=
  (rfl)

/-- Coercion of `PaperLib.PoincareHopf.orientedUnitRatio` to `ℂ`. -/
@[simp, grind =]
theorem coe_orientedUnitRatio (ω : Orientation ℝ V (Fin 2)) (hV : Module.finrank ℝ V = 2)
    (u v : V) (hu : u ≠ 0) (hv : v ≠ 0) :
    (orientedUnitRatio ω hV u v hu hv : ℂ) =
      let _ : Fact (Module.finrank ℝ V = 2) := ⟨hV⟩
      ((‖u‖ * ‖v‖)⁻¹ : ℝ) • ω.kahler u v :=
  (rfl)

/-- The oriented unit ratio of a nonzero vector with itself is `1`. -/
@[simp]
theorem orientedUnitRatio_self (ω : Orientation ℝ V (Fin 2)) (hV : Module.finrank ℝ V = 2)
    (u : V) (hu₁ hu₂ : u ≠ 0) : orientedUnitRatio ω hV u u hu₁ hu₂ = 1 := by
  let _ : Fact (Module.finrank ℝ V = 2) := ⟨hV⟩
  ext; simp only [coe_orientedUnitRatio, ω.kahler_apply_self, Complex.real_smul, Circle.coe_one]
  have huC : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu₁)
  push_cast; field_simp

/-- Negating the first vector negates `PaperLib.PoincareHopf.orientedUnitRatio`. -/
@[simp]
theorem orientedUnitRatio_neg_left (ω : Orientation ℝ V (Fin 2)) (hV : Module.finrank ℝ V = 2)
    {u v : V} (hnu : -u ≠ 0) (hv : v ≠ 0) :
    orientedUnitRatio ω hV (-u) v hnu hv = -orientedUnitRatio ω hV u v (neg_ne_zero.1 hnu) hv := by
  let _ : Fact (Module.finrank ℝ V = 2) := ⟨hV⟩
  ext; simp only [coe_orientedUnitRatio, map_neg, LinearMap.neg_apply, norm_neg, smul_neg,
    Circle.coe_neg]

/-- Negating the second vector negates `PaperLib.PoincareHopf.orientedUnitRatio`. -/
@[simp]
theorem orientedUnitRatio_neg_right (ω : Orientation ℝ V (Fin 2)) (hV : Module.finrank ℝ V = 2)
    {u v : V} (hu : u ≠ 0) (hnv : -v ≠ 0) :
    orientedUnitRatio ω hV u (-v) hu hnv = -orientedUnitRatio ω hV u v hu (neg_ne_zero.1 hnv) := by
  let _ : Fact (Module.finrank ℝ V = 2) := ⟨hV⟩
  ext; simp only [coe_orientedUnitRatio, map_neg, norm_neg, smul_neg, Circle.coe_neg]

/-- Multiplicative cocycle identity for `PaperLib.PoincareHopf.orientedUnitRatio`. -/
@[simp]
theorem orientedUnitRatio_mul (ω : Orientation ℝ V (Fin 2)) (hV : Module.finrank ℝ V = 2)
    {u v w : V} (hu : u ≠ 0) (hv₁ hv₂ : v ≠ 0) (hw : w ≠ 0) :
    orientedUnitRatio ω hV u v hu hv₁ * orientedUnitRatio ω hV v w hv₂ hw =
      orientedUnitRatio ω hV u w hu hw := by
  let _ : Fact (Module.finrank ℝ V = 2) := ⟨hV⟩
  ext; simp only [Circle.coe_mul, coe_orientedUnitRatio, Complex.real_smul]
  have huC : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu)
  have hvC : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv₁)
  have hwC : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
  rw [show (((‖u‖ * ‖v‖)⁻¹ : ℝ) : ℂ) * ω.kahler u v *
      ((((‖v‖ * ‖w‖)⁻¹ : ℝ) : ℂ) * ω.kahler v w) =
      (((‖u‖ * ‖v‖)⁻¹ : ℝ) : ℂ) * (((‖v‖ * ‖w‖)⁻¹ : ℝ) : ℂ) *
        (ω.kahler u v * ω.kahler v w) by ring, ω.kahler_mul v u w]
  push_cast; field_simp

/-- Inverting `PaperLib.PoincareHopf.orientedUnitRatio` swaps the two vectors. -/
@[simp]
theorem orientedUnitRatio_inv (ω : Orientation ℝ V (Fin 2)) (hV : Module.finrank ℝ V = 2)
    (u v : V) (hu : u ≠ 0) (hv : v ≠ 0) :
    (orientedUnitRatio ω hV u v hu hv)⁻¹ = orientedUnitRatio ω hV v u hv hu := by
  let _ : Fact (Module.finrank ℝ V = 2) := ⟨hV⟩
  ext; rw [Circle.coe_inv_eq_conj, coe_orientedUnitRatio, coe_orientedUnitRatio,
    Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, ← ω.kahler_swap,
    mul_comm ‖u‖ ‖v‖]

/-- Positive scaling of the first vector preserves `PaperLib.PoincareHopf.orientedUnitRatio`. -/
theorem orientedUnitRatio_smul_left_of_pos (ω : Orientation ℝ V (Fin 2))
    (hV : Module.finrank ℝ V = 2) {r : ℝ} (hr : 0 < r) {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) :
    orientedUnitRatio ω hV (r • u) v (smul_ne_zero hr.ne' hu) hv =
      orientedUnitRatio ω hV u v hu hv := by
  let _ : Fact (Module.finrank ℝ V = 2) := ⟨hV⟩
  ext; simp only [coe_orientedUnitRatio, map_smul, LinearMap.smul_apply, norm_smul,
    Real.norm_of_nonneg hr.le, Complex.real_smul]
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have huC : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu)
  have hvC : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv)
  push_cast; field_simp

/-- Positive scaling of the second vector preserves `PaperLib.PoincareHopf.orientedUnitRatio`. -/
theorem orientedUnitRatio_smul_right_of_pos (ω : Orientation ℝ V (Fin 2))
    (hV : Module.finrank ℝ V = 2) {r : ℝ} (hr : 0 < r) {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) :
    orientedUnitRatio ω hV u (r • v) hu (smul_ne_zero hr.ne' hv) =
      orientedUnitRatio ω hV u v hu hv := by
  let _ : Fact (Module.finrank ℝ V = 2) := ⟨hV⟩
  ext; simp only [coe_orientedUnitRatio, map_smul, norm_smul, Real.norm_of_nonneg hr.le,
    Complex.real_smul]
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have huC : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu)
  have hvC : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv)
  push_cast; field_simp

/-- On `ℂ` with `Complex.orientation`, `orientedUnitRatio` coerces to
`((‖u‖ * ‖v‖)⁻¹ : ℝ) • (v * conj u)`. -/
theorem orientedUnitRatio_complex_eq (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) :
    (orientedUnitRatio Complex.orientation Complex.finrank_real_complex u v hu hv : ℂ) =
      ((‖u‖ * ‖v‖)⁻¹ : ℝ) • (v * conj u) := by
  let _ := Complex.finrank_real_complex_fact; simp only [coe_orientedUnitRatio, Complex.kahler]

/-- Continuity of `PaperLib.PoincareHopf.orientedUnitRatio` along continuous nowhere-vanishing
vector families. -/
theorem continuous_orientedUnitRatio {X : Type*} [TopologicalSpace X]
    (ω : Orientation ℝ V (Fin 2)) (hV : Module.finrank ℝ V = 2) {u v : X → V}
    (hu_cont : Continuous u) (hv_cont : Continuous v) (hu : ∀ x, u x ≠ 0) (hv : ∀ x, v x ≠ 0) :
    Continuous (fun x ↦ orientedUnitRatio ω hV (u x) (v x) (hu x) (hv x)) := by
  let _ : Fact (Module.finrank ℝ V = 2) := ⟨hV⟩
  have hnorm : Continuous (fun x ↦ (‖u x‖ * ‖v x‖)⁻¹) :=
    ((continuous_norm.comp hu_cont).mul (continuous_norm.comp hv_cont)).inv₀ fun x ↦
      mul_ne_zero (norm_ne_zero_iff.2 (hu x)) (norm_ne_zero_iff.2 (hv x))
  have hkahler : Continuous (fun x ↦ ω.kahler (u x) (v x)) := by
    simp_rw [ω.kahler_apply_apply, Complex.real_smul]
    exact (Complex.continuous_ofReal.comp (hu_cont.inner hv_cont)).add
      ((Complex.continuous_ofReal.comp (ω.areaForm'.isBoundedBilinearMap.continuous.comp
        (hu_cont.prodMk hv_cont))).mul continuous_const)
  exact Continuous.subtype_mk (hnorm.smul hkahler) _

end OrientedUnitRatio

section RelativeWinding

/-- Pointwise normalization of a nowhere-vanishing continuous map `Circle → ℂ` to `Circle`. -/
def unitizeMap (f : C(Circle, ℂ)) (hf : ∀ z, f z ≠ 0) : C(Circle, Circle) where
  toFun z := ⟨(‖f z‖⁻¹ : ℝ) • f z, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hf z))])⟩
  continuous_toFun := Continuous.subtype_mk (((continuous_norm.comp f.continuous).inv₀
    fun z ↦ norm_ne_zero_iff.2 (hf z)).smul f.continuous) _

@[simp, grind =]
theorem coe_unitizeMap (f : C(Circle, ℂ)) (hf : ∀ z, f z ≠ 0) (z : Circle) :
    (unitizeMap f hf z : ℂ) = (‖f z‖⁻¹ : ℝ) • f z := (rfl)

/-- The `Circle`-valued relative direction map `z ↦ orientedUnitRatio (γ' z) (X z)` along an
immersed loop with tangent `γ'` and field `X`. -/
def relativeDirection (γ' X : C(Circle, ℂ)) (hγ' : ∀ z, γ' z ≠ 0) (hX : ∀ z, X z ≠ 0) :
    C(Circle, Circle) where
  toFun z := orientedUnitRatio Complex.orientation Complex.finrank_real_complex
    (γ' z) (X z) (hγ' z) (hX z)
  continuous_toFun := continuous_orientedUnitRatio Complex.orientation
    Complex.finrank_real_complex γ'.continuous X.continuous hγ' hX

/-- Definitional unfolding of `PaperLib.PoincareHopf.relativeDirection`. -/
theorem relativeDirection_def (γ' X : C(Circle, ℂ)) (hγ' : ∀ z, γ' z ≠ 0) (hX : ∀ z, X z ≠ 0) :
    relativeDirection γ' X hγ' hX =
      ⟨fun z ↦ orientedUnitRatio Complex.orientation Complex.finrank_real_complex
        (γ' z) (X z) (hγ' z) (hX z),
        continuous_orientedUnitRatio Complex.orientation Complex.finrank_real_complex
          γ'.continuous X.continuous hγ' hX⟩ :=
  (rfl)

@[simp, grind =]
theorem relativeDirection_apply (γ' X : C(Circle, ℂ)) (hγ' : ∀ z, γ' z ≠ 0)
    (hX : ∀ z, X z ≠ 0) (z : Circle) :
    relativeDirection γ' X hγ' hX z =
      orientedUnitRatio Complex.orientation Complex.finrank_real_complex
        (γ' z) (X z) (hγ' z) (hX z) :=
  (rfl)

/-- Factorization of `relativeDirection` as `unitizeMap X * (unitizeMap γ')⁻¹`. -/
theorem relativeDirection_eq_unitizeMap_mul_inv (γ' X : C(Circle, ℂ))
    (hγ' : ∀ z, γ' z ≠ 0) (hX : ∀ z, X z ≠ 0) :
    relativeDirection γ' X hγ' hX = unitizeMap X hX * (unitizeMap γ' hγ')⁻¹ := by
  ext z; rw [relativeDirection_apply, orientedUnitRatio_complex_eq, mul_apply,
    inv_apply, Circle.coe_mul, Circle.coe_inv_eq_conj, coe_unitizeMap,
    coe_unitizeMap, Complex.real_smul, Complex.real_smul, Complex.real_smul,
    map_mul, Complex.conj_ofReal]; push_cast; ring

/-- The **relative winding number** of a nowhere-vanishing vector field `X` along a continuous
immersed loop with nonzero tangent `γ'`, defined as the circle mapping degree of
`z ↦ orientedUnitRatio Complex.orientation (γ' z) (X z)`. -/
def relativeWinding (γ' X : C(Circle, ℂ)) (hγ' : ∀ z, γ' z ≠ 0) (hX : ∀ z, X z ≠ 0) : ℤ :=
  (relativeDirection γ' X hγ' hX).circleDegree

/-- Definitional unfolding of `PaperLib.PoincareHopf.relativeWinding`. -/
theorem relativeWinding_def (γ' X : C(Circle, ℂ)) (hγ' : ∀ z, γ' z ≠ 0) (hX : ∀ z, X z ≠ 0) :
    relativeWinding γ' X hγ' hX = (relativeDirection γ' X hγ' hX).circleDegree := (rfl)

/-- `relativeWinding γ' X` equals the difference of circle mapping degrees of `unitizeMap X` and
`unitizeMap γ'`. -/
theorem relativeWinding_eq_circleDegree_sub (γ' X : C(Circle, ℂ))
    (hγ' : ∀ z, γ' z ≠ 0) (hX : ∀ z, X z ≠ 0) :
    relativeWinding γ' X hγ' hX =
      (unitizeMap X hX).circleDegree - (unitizeMap γ' hγ').circleDegree := by
  rw [relativeWinding_def, relativeDirection_eq_unitizeMap_mul_inv, ContinuousMap.circleDegree_mul,
    PaperLib.Topology.Circle.circleDegree_inv, sub_eq_add_neg]

/-- Existence of a continuous real angle lift for `relativeDirection γ' X`. -/
theorem exists_isCircleLift_relativeDirection (γ' X : C(Circle, ℂ))
    (hγ' : ∀ z, γ' z ≠ 0) (hX : ∀ z, X z ≠ 0) :
    ∃ α : ℝ → ℝ, (relativeDirection γ' X hγ' hX).IsCircleLift α :=
  (relativeDirection γ' X hγ' hX).exists_isCircleLift

/-- Any continuous angle lift `α : ℝ → ℝ` of `z ↦ orientedUnitRatio (γ' z) (X z)` satisfies
`α (2 * π) - α 0 = 2 * π * relativeWinding γ' X`. -/
theorem angleLift_sub_eq_two_pi_mul_relativeWinding (γ' X : C(Circle, ℂ))
    (hγ' : ∀ z, γ' z ≠ 0) (hX : ∀ z, X z ≠ 0) {α : ℝ → ℝ} (hα_cont : Continuous α)
    (hα_exp : ∀ t : ℝ, Circle.exp (α t) =
      orientedUnitRatio Complex.orientation Complex.finrank_real_complex
        (γ' (Circle.exp t)) (X (Circle.exp t)) (hγ' _) (hX _)) :
    α (2 * π) - α 0 = 2 * π * relativeWinding γ' X hγ' hX := by
  have hlift : (relativeDirection γ' X hγ' hX).IsCircleLift α :=
    ContinuousMap.isCircleLift_iff.2 ⟨hα_cont, hα_exp⟩
  have hper := hlift.add_two_pi 0; rw [zero_add] at hper; rw [relativeWinding_def]; linarith

/-- Existence of a continuous angle lift `α : ℝ → ℝ` with total increment
`2 * π * relativeWinding γ' X`. -/
theorem exists_angleLift_relativeWinding (γ' X : C(Circle, ℂ))
    (hγ' : ∀ z, γ' z ≠ 0) (hX : ∀ z, X z ≠ 0) :
    ∃ α : ℝ → ℝ, Continuous α ∧
      (∀ t : ℝ, Circle.exp (α t) =
        orientedUnitRatio Complex.orientation Complex.finrank_real_complex
          (γ' (Circle.exp t)) (X (Circle.exp t)) (hγ' _) (hX _)) ∧
      α (2 * π) - α 0 = 2 * π * relativeWinding γ' X hγ' hX := by
  obtain ⟨α, hα⟩ := exists_isCircleLift_relativeDirection γ' X hγ' hX
  exact ⟨α, hα.continuous, hα.exp_eq,
    angleLift_sub_eq_two_pi_mul_relativeWinding γ' X hγ' hX hα.continuous hα.exp_eq⟩

/-! #### Reversal of an immersed loop -/

/-- Reversed tangent loop `z ↦ -γ' z⁻¹`. -/
def reverseTangent (γ' : C(Circle, ℂ)) : C(Circle, ℂ) :=
  -(γ'.comp (Homeomorph.inv Circle).toContinuousMap)

/-- Reversed vector field `z ↦ X z⁻¹`. -/
def reverseField (X : C(Circle, ℂ)) : C(Circle, ℂ) :=
  X.comp (Homeomorph.inv Circle).toContinuousMap

@[simp, grind =]
theorem reverseTangent_apply (γ' : C(Circle, ℂ)) (z : Circle) :
    reverseTangent γ' z = -γ' z⁻¹ := (rfl)

@[simp, grind =]
theorem reverseField_apply (X : C(Circle, ℂ)) (z : Circle) : reverseField X z = X z⁻¹ := (rfl)

theorem reverseTangent_ne_zero {γ' : C(Circle, ℂ)} (hγ' : ∀ z, γ' z ≠ 0) (z : Circle) :
    reverseTangent γ' z ≠ 0 := by rw [reverseTangent_apply]; exact neg_ne_zero.2 (hγ' z⁻¹)

theorem reverseField_ne_zero {X : C(Circle, ℂ)} (hX : ∀ z, X z ≠ 0) (z : Circle) :
    reverseField X z ≠ 0 := by rw [reverseField_apply]; exact hX z⁻¹

/-- **Loop reversal negates relative winding.** Reversing the orientation of a loop
(`z ↦ γ' z⁻¹` with tangent `z ↦ -γ' z⁻¹` and field `z ↦ X z⁻¹`) negates `relativeWinding`. -/
theorem relativeWinding_reverse (γ' X : C(Circle, ℂ))
    (hγ' : ∀ z, γ' z ≠ 0) (hX : ∀ z, X z ≠ 0) :
    relativeWinding (reverseTangent γ') (reverseField X)
        (reverseTangent_ne_zero hγ') (reverseField_ne_zero hX) =
      -relativeWinding γ' X hγ' hX := by
  have hdir : relativeDirection (reverseTangent γ') (reverseField X)
        (reverseTangent_ne_zero hγ') (reverseField_ne_zero hX) =
      -((relativeDirection γ' X hγ' hX).comp (Homeomorph.inv Circle).toContinuousMap) := by
    ext z; simp [relativeDirection_apply]
  rw [relativeWinding_def, hdir, ContinuousMap.circleDegree_neg, ContinuousMap.circleDegree_comp,
    ContinuousMap.circleDegree_inv, mul_neg_one, relativeWinding_def]

/-- Loop reversal for arbitrary continuous maps agreeing pointwise with `z ↦ -γ' z⁻¹` and
`z ↦ X z⁻¹`. -/
theorem relativeWinding_reverse_of_eq (γ' X γ'_rev X_rev : C(Circle, ℂ))
    (hγ' : ∀ z, γ' z ≠ 0) (hX : ∀ z, X z ≠ 0)
    (hγ'_rev : ∀ z, γ'_rev z ≠ 0) (hX_rev : ∀ z, X_rev z ≠ 0)
    (h1 : ∀ z, γ'_rev z = -γ' z⁻¹) (h2 : ∀ z, X_rev z = X z⁻¹) :
    relativeWinding γ'_rev X_rev hγ'_rev hX_rev = -relativeWinding γ' X hγ' hX := by
  have hdir : relativeDirection γ'_rev X_rev hγ'_rev hX_rev =
      relativeDirection (reverseTangent γ') (reverseField X)
        (reverseTangent_ne_zero hγ') (reverseField_ne_zero hX) := by ext z; simp [h1 z, h2 z]
  rw [relativeWinding_def, hdir, ← relativeWinding_def, relativeWinding_reverse]

/-! #### Concatenation, crossing resolution, and spin-parity sign flip -/

/-- Concatenation of two `Circle`-indexed continuous maps `f₁, f₂ : C(Circle, ℂ)` agreeing at
`1 : Circle`. -/
def concatLoop (f₁ f₂ : C(Circle, ℂ)) (hf : f₁ 1 = f₂ 1) : C(Circle, ℂ) :=
  (f₁.toBasedLoop.trans (f₂.toBasedLoop.cast hf hf)).toCircle

theorem concatLoop_ne_zero {f₁ f₂ : C(Circle, ℂ)} (hf : f₁ 1 = f₂ 1)
    (hf₁ : ∀ z, f₁ z ≠ 0) (hf₂ : ∀ z, f₂ z ≠ 0) (z : Circle) : concatLoop f₁ f₂ hf z ≠ 0 := by
  obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z
  simp only [concatLoop, Path.toCircle_unitToCircle, Path.trans_apply, Path.cast_coe,
    ContinuousMap.toBasedLoop_apply]
  split_ifs <;> [exact hf₁ _; exact hf₂ _]

/-- **Concatenation adds relative windings.** Concatenating two loops with matching base tangents
and base field vectors sums their `relativeWinding`. -/
theorem relativeWinding_concat (γ₁' γ₂' X₁ X₂ : C(Circle, ℂ))
    (hγ₁' : ∀ z, γ₁' z ≠ 0) (hγ₂' : ∀ z, γ₂' z ≠ 0) (hX₁ : ∀ z, X₁ z ≠ 0) (hX₂ : ∀ z, X₂ z ≠ 0)
    (hγ_base : γ₁' 1 = γ₂' 1) (hX_base : X₁ 1 = X₂ 1) :
    relativeWinding (concatLoop γ₁' γ₂' hγ_base) (concatLoop X₁ X₂ hX_base)
        (concatLoop_ne_zero hγ_base hγ₁' hγ₂') (concatLoop_ne_zero hX_base hX₁ hX₂) =
      relativeWinding γ₁' X₁ hγ₁' hX₁ + relativeWinding γ₂' X₂ hγ₂' hX₂ := by
  let u₁ := relativeDirection γ₁' X₁ hγ₁' hX₁; let u₂ := relativeDirection γ₂' X₂ hγ₂' hX₂
  have hu : u₁ 1 = u₂ 1 := by simp only [u₁, u₂, relativeDirection_apply, hγ_base, hX_base]
  let p₁ : Path (u₁ 1) (u₁ 1) := u₁.toBasedLoop
  let p₂ : Path (u₁ 1) (u₁ 1) := u₂.toBasedLoop.cast hu hu
  have hdir : relativeDirection (concatLoop γ₁' γ₂' hγ_base) (concatLoop X₁ X₂ hX_base)
        (concatLoop_ne_zero hγ_base hγ₁' hγ₂') (concatLoop_ne_zero hX_base hX₁ hX₂) =
      (p₁.trans p₂).toCircle := by
    ext z; obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z
    simp only [relativeDirection_apply, coe_orientedUnitRatio, concatLoop, p₁, p₂,
      ContinuousMap.toBasedLoop_apply, Path.toCircle_unitToCircle, Path.trans_apply, Path.cast_coe]
    split_ifs <;> rfl
  have hp₂_deg : Circle.degree p₂ = u₂.circleDegree := by
    rw [← Circle.degree_toBasedLoop u₂]; exact Circle.degree_congr p₂ u₂.toBasedLoop fun _ ↦ rfl
  rw [relativeWinding_def, hdir, ContinuousMap.circleDegree_toCircle, Circle.degree_trans,
    Circle.degree_toBasedLoop u₁, hp₂_deg, relativeWinding_def, relativeWinding_def]

/-- Smoothing a transverse crossing between two loops `(γ₁', X₁)` and `(γ₂', X₂)` by inserting
opposite turning paths `α : Path (γ₁' 1) (γ₂' 1)` and `α.symm` (and field paths `β` and `β.symm`)
yields a single loop whose `relativeWinding` equals the sum of the two individual windings. -/
theorem relativeWinding_smoothCrossing (γ₁' γ₂' X₁ X₂ : C(Circle, ℂ))
    (hγ₁' : ∀ z, γ₁' z ≠ 0) (hγ₂' : ∀ z, γ₂' z ≠ 0) (hX₁ : ∀ z, X₁ z ≠ 0) (hX₂ : ∀ z, X₂ z ≠ 0)
    (α : Path (γ₁' 1) (γ₂' 1)) (hα : ∀ t, α t ≠ 0) (β : Path (X₁ 1) (X₂ 1)) (hβ : ∀ t, β t ≠ 0) :
    let γ_res' : C(Circle, ℂ) :=
      ((γ₁'.toBasedLoop.trans α).trans (γ₂'.toBasedLoop.trans α.symm)).toCircle
    let X_res : C(Circle, ℂ) :=
      ((X₁.toBasedLoop.trans β).trans (X₂.toBasedLoop.trans β.symm)).toCircle
    ∃ (hγ_res' : ∀ z, γ_res' z ≠ 0) (hX_res : ∀ z, X_res z ≠ 0),
      relativeWinding γ_res' X_res hγ_res' hX_res =
        relativeWinding γ₁' X₁ hγ₁' hX₁ + relativeWinding γ₂' X₂ hγ₂' hX₂ := by
  intro γ_res' X_res
  have hγ_res' : ∀ z, γ_res' z ≠ 0 := fun z ↦ by
    obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z
    simp only [γ_res', Path.toCircle_unitToCircle, Path.trans_apply, Path.symm_apply,
      ContinuousMap.toBasedLoop_apply]
    split_ifs <;> [exact hγ₁' _; exact hα _; exact hγ₂' _; exact hα _]
  have hX_res : ∀ z, X_res z ≠ 0 := fun z ↦ by
    obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z
    simp only [X_res, Path.toCircle_unitToCircle, Path.trans_apply, Path.symm_apply,
      ContinuousMap.toBasedLoop_apply]
    split_ifs <;> [exact hX₁ _; exact hβ _; exact hX₂ _; exact hβ _]
  refine ⟨hγ_res', hX_res, ?_⟩
  let u₁ := relativeDirection γ₁' X₁ hγ₁' hX₁; let u₂ := relativeDirection γ₂' X₂ hγ₂' hX₂
  let q : Path (u₁ 1) (u₂ 1) :=
    { toFun := fun t ↦ orientedUnitRatio Complex.orientation Complex.finrank_real_complex
        (α t) (β t) (hα t) (hβ t)
      continuous_toFun := continuous_orientedUnitRatio Complex.orientation
        Complex.finrank_real_complex α.continuous β.continuous hα hβ
      source' := by simp [u₁, relativeDirection_apply]
      target' := by simp [u₂, relativeDirection_apply] }
  let loop : Path (u₁ 1) (u₁ 1) :=
    ((u₁.toBasedLoop.trans q).trans (u₂.toBasedLoop.trans q.symm))
  have hdir : relativeDirection γ_res' X_res hγ_res' hX_res = loop.toCircle := by
    ext z; obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z
    simp only [relativeDirection_apply, coe_orientedUnitRatio, γ_res', X_res, loop,
      Path.toCircle_unitToCircle, Path.trans_apply, Path.symm_apply,
      ContinuousMap.toBasedLoop_apply]
    split_ifs <;> rfl
  have hp : (2 * π : ℝ) ≠ 0 := by positivity
  have hmul : (relativeWinding γ_res' X_res hγ_res' hX_res : ℝ) * (2 * π) =
      ((relativeWinding γ₁' X₁ hγ₁' hX₁ + relativeWinding γ₂' X₂ hγ₂' hX₂ : ℤ) : ℝ) * (2 * π) := by
    rw [relativeWinding_def, hdir, ContinuousMap.circleDegree_toCircle,
      ← Circle.angleChange_eq_degree_mul, Circle.angleChange_trans, Circle.angleChange_trans,
      Circle.angleChange_trans, Circle.angleChange_symm, Circle.angleChange_eq_degree_mul,
      Circle.angleChange_eq_degree_mul, Circle.degree_toBasedLoop u₁, Circle.degree_toBasedLoop u₂,
      ← relativeWinding_def, ← relativeWinding_def]; push_cast; ring
  exact_mod_cast mul_right_cancel₀ hp hmul

/-- Spin sign `(-1) ^ (1 + w.natAbs)` of an immersed loop of relative winding `w`. -/
def loopSpinSign (w : ℤ) : ℤ := (-1 : ℤ) ^ (1 + w.natAbs)

/-- Definitional unfolding of `PaperLib.PoincareHopf.loopSpinSign`. -/
theorem loopSpinSign_def (w : ℤ) : loopSpinSign w = (-1 : ℤ) ^ (1 + w.natAbs) := (rfl)

/-- `loopSpinSign` is invariant under negation of relative winding (loop reversal). -/
@[simp]
theorem loopSpinSign_neg (w : ℤ) : loopSpinSign (-w) = loopSpinSign w := by simp [loopSpinSign]

private lemma neg_one_pow_natAbs_eq (n : ℤ) :
    (-1 : ℤ) ^ n.natAbs = if (2 : ℤ) ∣ n then 1 else -1 := by
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one n.natAbs with h | h <;> rw [h]
  · have h2 : (2 : ℤ) ∣ n := Int.ofNat_dvd_left.2 (Nat.dvd_of_mod_eq_zero h); simp [h2]
  · have h2 : ¬ (2 : ℤ) ∣ n := fun hd ↦ by have := Int.ofNat_dvd_left.1 hd; omega
    simp [h2]

private lemma neg_one_pow_natAbs_add (a b : ℤ) :
    (-1 : ℤ) ^ (a + b).natAbs = (-1 : ℤ) ^ a.natAbs * (-1 : ℤ) ^ b.natAbs := by
  rw [neg_one_pow_natAbs_eq, neg_one_pow_natAbs_eq, neg_one_pow_natAbs_eq]
  rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
    rcases Int.emod_two_eq_zero_or_one b with hb | hb <;>
    simp [Int.dvd_iff_emod_eq_zero, Int.add_emod, ha, hb]

/-- Adding two relative windings multiplies their `loopSpinSign`s with an extra `-1` factor:
`(-1)^(1 + |w₁ + w₂|) = - ((-1)^(1 + |w₁|) * (-1)^(1 + |w₂|))`. -/
theorem loopSpinSign_add (w₁ w₂ : ℤ) :
    loopSpinSign (w₁ + w₂) = -(loopSpinSign w₁ * loopSpinSign w₂) := by
  simp only [loopSpinSign_def, pow_add, pow_one, neg_one_pow_natAbs_add]; ring

/-- Resolving a crossing between two loops by concatenation flips the product of `loopSpinSign`s
by `-1`. -/
theorem loopSpinSign_concat (γ₁' γ₂' X₁ X₂ : C(Circle, ℂ))
    (hγ₁' : ∀ z, γ₁' z ≠ 0) (hγ₂' : ∀ z, γ₂' z ≠ 0) (hX₁ : ∀ z, X₁ z ≠ 0) (hX₂ : ∀ z, X₂ z ≠ 0)
    (hγ_base : γ₁' 1 = γ₂' 1) (hX_base : X₁ 1 = X₂ 1) :
    loopSpinSign (relativeWinding (concatLoop γ₁' γ₂' hγ_base) (concatLoop X₁ X₂ hX_base)
        (concatLoop_ne_zero hγ_base hγ₁' hγ₂') (concatLoop_ne_zero hX_base hX₁ hX₂)) =
      -(loopSpinSign (relativeWinding γ₁' X₁ hγ₁' hX₁) *
        loopSpinSign (relativeWinding γ₂' X₂ hγ₂' hX₂)) := by
  rw [relativeWinding_concat, loopSpinSign_add]

/-- Merging two distinct loops `i ≠ j` in a finite loop configuration into a single loop of
winding `w i + w j` negates the total spin sign product `∏ k, (-1)^(1 + |w k|)`. -/
theorem prod_loopSpinSign_resolveCrossing {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (w : ι → ℤ) :
    loopSpinSign (w i + w j) * ∏ k ∈ (s.erase i).erase j, loopSpinSign (w k) =
      -∏ k ∈ s, loopSpinSign (w k) := by
  have hj_er : j ∈ s.erase i := Finset.mem_erase.2 ⟨hij.symm, hj⟩
  rw [← Finset.mul_prod_erase s (fun k ↦ loopSpinSign (w k)) hi,
    ← Finset.mul_prod_erase (s.erase i) (fun k ↦ loopSpinSign (w k)) hj_er, loopSpinSign_add]; ring

/-! #### Crossing an isolated singularity -/

/-- Counterclockwise circular loop `w ↦ c + r * w` in `ℂ`. -/
def circleLoop (c : ℂ) (r : ℝ) : C(Circle, ℂ) where
  toFun w := c + (r : ℂ) * (w : ℂ)
  continuous_toFun := by fun_prop

/-- Unit-speed tangent field `w ↦ i * r * w` along `circleLoop c r`. -/
def circleTangent (r : ℝ) : C(Circle, ℂ) where
  toFun w := Complex.I * (r : ℂ) * (w : ℂ)
  continuous_toFun := by fun_prop

@[simp, grind =]
theorem circleLoop_apply (c : ℂ) (r : ℝ) (w : Circle) :
    circleLoop c r w = c + (r : ℂ) * (w : ℂ) := (rfl)

@[simp, grind =]
theorem circleTangent_apply (r : ℝ) (w : Circle) :
    circleTangent r w = Complex.I * (r : ℂ) * (w : ℂ) := (rfl)

theorem circleTangent_ne_zero {r : ℝ} (hr : r ≠ 0) (w : Circle) : circleTangent r w ≠ 0 := by
  simp only [circleTangent_apply, ne_eq, mul_eq_zero, Complex.I_ne_zero, Complex.ofReal_eq_zero,
    hr, Circle.coe_ne_zero, or_self, not_false_eq_true]

private lemma norm_add_mul_circle (c : ℂ) {r : ℝ} (hr : 0 ≤ r) (w : Circle) :
    ‖c + (r : ℂ) * (w : ℂ) - c‖ = r := by
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    Circle.norm_coe, mul_one]

/-- **Circle mapping degree on an arbitrary circle `sphere c r` equals the sum of local vector
field indices inside `ball c r`.** -/
theorem circleDegree_circle_eq_sum_vectorFieldIndex {v : ℂ → ℂ} (hv : Continuous v)
    (c : ℂ) {r : ℝ} (hr : 0 < r) {Z : Finset ℂ}
    (hZ : ∀ z ∈ closedBall c r, z ∈ Z ↔ v z = 0) (hZball : ∀ z ∈ Z, z ∈ ball c r)
    (u : C(Circle, Circle))
    (hu : ∀ w : Circle, (u w : ℂ) = (‖v (c + (r : ℂ) * w)‖⁻¹ : ℝ) • v (c + (r : ℂ) * w)) :
    u.circleDegree =
      ∑ z ∈ Z, vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex
        (v := fun x : ℂ ↦ (v x : TangentSpace 𝓘(ℝ, ℂ) x))
        (continuous_totalSpaceMk_model hv) z := by
  classical
  let Φ := Diffeomorph.smulAdd (𝕜 := ℝ) (E := ℂ) 1 r c hr.ne'
  have hΦ_eq : ∀ y : ℂ, Φ y = c + (r : ℂ) * y := fun y ↦ by
    simp only [Φ, Diffeomorph.smulAdd_apply, Complex.real_smul]; ring
  have hv_sphere : ∀ w : Circle, v (c + (r : ℂ) * w) ≠ 0 := fun w h0 ↦ by
    have hball := mem_ball_iff_norm.1 (hZball _ ((hZ _
      (mem_closedBall_iff_norm.2 (norm_add_mul_circle c hr.le w).le)).2 h0))
    linarith [norm_add_mul_circle c hr.le w]
  let g₀ : ℂ → ℂ := fun y ↦ (r⁻¹ : ℝ) • v (c + (r : ℂ) * y)
  have hg₀_cont : Continuous g₀ := by fun_prop
  let g : ℂ → ℂ := fun y ↦ if ‖y‖ ≤ 1 then g₀ y else (‖y‖ : ℂ) * g₀ ((‖y‖⁻¹ : ℝ) • y)
  have hg_cont : Continuous g := by
    have hcont2 : ContinuousOn (fun y : ℂ ↦ (‖y‖ : ℂ) * g₀ ((‖y‖⁻¹ : ℝ) • y))
        {y : ℂ | 1 ≤ ‖y‖} :=
      (Complex.continuous_ofReal.comp continuous_norm).continuousOn.mul
        (hg₀_cont.comp_continuousOn (((continuous_norm (E := ℂ)).continuousOn.inv₀
          fun y (hy : 1 ≤ ‖y‖) ↦ by linarith).smul
            (continuousOn_id : ContinuousOn (fun y : ℂ ↦ y) _)))
    rw [← continuousOn_univ, ← show {y : ℂ | ‖y‖ ≤ 1} ∪ {y : ℂ | 1 ≤ ‖y‖} = univ
      by ext y; simp [le_total]]
    refine ContinuousOn.union_of_isClosed
      (hg₀_cont.continuousOn.congr fun y (hy : ‖y‖ ≤ 1) ↦ by
        dsimp only [g]; rw [ite_eq_left_iff.2 fun h ↦ absurd hy h])
      (hcont2.congr fun y (hy : 1 ≤ ‖y‖) ↦ by
        dsimp only [g]; split_ifs with hle
        · have heq : ‖y‖ = 1 := le_antisymm hle hy; simp [heq]
        · rfl)
      (isClosed_le continuous_norm continuous_const) (isClosed_le continuous_const continuous_norm)
  let Z' : Finset ℂ := Z.image Φ.symm
  have hZ' : ∀ y : ℂ, y ∈ Z' ↔ g y = 0 := fun y ↦ by
    dsimp only [Z', g]; rw [Finset.mem_image]
    split_ifs with hle
    · have hmem : Φ y ∈ closedBall c r := by
        rw [hΦ_eq, mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr.le]; exact mul_le_of_le_one_right hr.le hle
      simp only [g₀, smul_eq_zero, inv_eq_zero, hr.ne', false_or, ← hΦ_eq, ← hZ (Φ y) hmem]
      exact ⟨fun ⟨z, hz, hzy⟩ ↦ by rw [← hzy, Φ.apply_symm_apply]; exact hz,
        fun hy ↦ ⟨Φ y, hy, Φ.symm_apply_apply y⟩⟩
    · have hy0 : y ≠ 0 := norm_ne_zero_iff.1 (by linarith)
      let w : Circle := ⟨(‖y‖⁻¹ : ℝ) • y, mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg y)),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hy0)])⟩
      have hg_ne : (‖y‖ : ℂ) * g₀ ((‖y‖⁻¹ : ℝ) • y) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hy0))
          (smul_ne_zero (inv_ne_zero hr.ne') (hv_sphere w))
      simp only [hg_ne, iff_false, not_exists, not_and]; intro z hz hzy
      have hnorm_y : ‖y‖ < 1 := by
        rw [← hzy, Diffeomorph.smulAdd_symm_apply, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
        exact (inv_mul_lt_one₀ hr).2 (mem_ball_iff_norm.1 (hZball z hz))
      linarith
  have hZ'ball : ∀ y ∈ Z', ‖y‖ < 1 := fun y hy ↦ by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    rw [Diffeomorph.smulAdd_symm_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    exact (inv_mul_lt_one₀ hr).2 (mem_ball_iff_norm.1 (hZball z hz))
  have hu_g : ∀ w : Circle, (u w : ℂ) = (‖g w‖⁻¹ : ℝ) • g w := fun w ↦ by
    dsimp only [g]; rw [ite_eq_left_iff.2 fun h ↦ absurd (Circle.norm_coe w).le h, hu w]
    dsimp only [g₀]; rw [smul_smul, show (‖(r⁻¹ : ℝ) • v (c + (r : ℂ) * ↑w)‖)⁻¹ * (r⁻¹ : ℝ) =
      ‖v (c + (r : ℂ) * ↑w)‖⁻¹ by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), mul_inv, inv_inv,
          mul_right_comm, mul_inv_cancel₀ hr.ne', one_mul]]
  rw [circleDegree_eq_sum_vectorFieldIndex hg_cont hZ' hZ'ball u hu_g]
  dsimp only [Z']; rw [Finset.sum_image (by intro _ _ _ _ h; exact Φ.symm.injective h)]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  set y : ℂ := Φ.symm z
  have hy_ball : y ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.2 (hZ'ball y (Finset.mem_image_of_mem _ hz))
  have hnhds : (fun x : ℂ ↦ (g x : TangentSpace 𝓘(ℝ, ℂ) x)) =ᶠ[𝓝 y]
      (fun x : ℂ ↦ (g₀ x : TangentSpace 𝓘(ℝ, ℂ) x)) := by
    filter_upwards [isOpen_ball.mem_nhds hy_ball] with x hx
    exact ite_eq_left_iff.2 fun h ↦ absurd (mem_ball_zero_iff.1 hx).le h
  rw [vectorFieldIndex_congr_nhds Complex.finrank_real_complex
    (continuous_totalSpaceMk_model hg_cont) (continuous_totalSpaceMk_model hg₀_cont) hnhds]
  have hpull_eq : (fun x : ℂ ↦ (g₀ x : TangentSpace 𝓘(ℝ, ℂ) x)) =
      VectorField.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ
        (fun x : ℂ ↦ (v x : TangentSpace 𝓘(ℝ, ℂ) x)) := funext fun x ↦ by
    have hfderiv : fderiv ℝ Φ x = r • ContinuousLinearMap.id ℝ ℂ := by
      rw [show (Φ : ℂ → ℂ) = fun y ↦ r • y + c from
        funext fun y ↦ by rw [hΦ_eq y, Complex.real_smul]; ring]
      exact (((hasFDerivAt_id x).const_smul r).add_const c).fderiv
    symm; refine (mpullback_eq_iff Φ.isLocalDiffeomorph
      (fun x : ℂ ↦ (v x : TangentSpace 𝓘(ℝ, ℂ) x)) x (g₀ x)).2 ?_
    rw [mfderiv_eq_fderiv]; change fderiv ℝ Φ x (g₀ x) = v (Φ x)
    rw [hfderiv, smul_apply, ContinuousLinearMap.id_apply, hΦ_eq x]
    dsimp only [g₀]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  rw [vectorFieldIndex_congr_nhds Complex.finrank_real_complex
    (continuous_totalSpaceMk_model hg₀_cont)
    (continuous_mpullback Φ.isLocalDiffeomorph (continuous_totalSpaceMk_model hv))
    (.of_forall fun x ↦ congrFun hpull_eq x),
    vectorFieldIndex_pullback Complex.finrank_real_complex Φ.isLocalDiffeomorph
      (continuous_totalSpaceMk_model hv) y]; simp [y]

/-- **Relative winding along a counterclockwise circle enclosing isolated zeros of `v`.** -/
theorem relativeWinding_circle_eq_vectorFieldIndex_sub_one {v : ℂ → ℂ} (hv : Continuous v)
    (c : ℂ) {r : ℝ} (hr : 0 < r) {Z : Finset ℂ}
    (hZ : ∀ z ∈ closedBall c r, z ∈ Z ↔ v z = 0) (hZball : ∀ z ∈ Z, z ∈ ball c r)
    (hv_circ : ∀ w : Circle, (v.comp (circleLoop c r)) w ≠ 0) :
    relativeWinding (circleTangent r)
        ((⟨v, hv⟩ : C(ℂ, ℂ)).comp (circleLoop c r)) (circleTangent_ne_zero hr.ne') hv_circ =
      (∑ z ∈ Z, vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex
        (v := fun x : ℂ ↦ (v x : TangentSpace 𝓘(ℝ, ℂ) x))
        (continuous_totalSpaceMk_model hv) z) - 1 := by
  let vC : C(ℂ, ℂ) := ⟨v, hv⟩; rw [relativeWinding_eq_circleDegree_sub]
  have huX : (unitizeMap (vC.comp (circleLoop c r)) hv_circ).circleDegree =
      ∑ z ∈ Z, vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex
        (v := fun x : ℂ ↦ (v x : TangentSpace 𝓘(ℝ, ℂ) x))
        (continuous_totalSpaceMk_model hv) z :=
    circleDegree_circle_eq_sum_vectorFieldIndex hv c hr hZ hZball _ fun _ ↦ rfl
  let iCircle : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.2 (by simp)⟩
  have huT : unitizeMap (circleTangent r) (circleTangent_ne_zero hr.ne') =
      ContinuousMap.const Circle iCircle * ContinuousMap.id Circle := by
    ext w; change (‖circleTangent r w‖⁻¹ : ℝ) • circleTangent r w = (iCircle : ℂ) * (w : ℂ)
    have hi : (iCircle : ℂ) = Complex.I := rfl
    rw [hi, circleTangent_apply, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le, Circle.norm_coe, mul_one, Complex.real_smul]
    push_cast; have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'; field_simp
  rw [huX, huT, ContinuousMap.circleDegree_mul, ContinuousMap.circleDegree_const,
    ContinuousMap.circleDegree_id, zero_add]

/-- **Crossing an isolated singularity (annulus version).** If two concentric circles
`circleLoop c r₁` and `circleLoop c r₂` bound an annulus `{z | r₁ ≤ ‖z - c‖ ≤ r₂}` containing a
single isolated zero `z₀` of a continuous vector field `v : ℂ → ℂ` (`z₀ ∈ ball c r₂`,
`z₀ ∉ closedBall c r₁`), then their `relativeWinding`s differ by `vectorFieldIndex ... z₀`. -/
theorem relativeWinding_across_singularity {v : ℂ → ℂ} (hv : Continuous v)
    (c : ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {z₀ : ℂ} (hz₀_ball : z₀ ∈ ball c r₂) (hz₀_not_closed : z₀ ∉ closedBall c r₁)
    (hz₀_unique : ∀ z ∈ closedBall c r₂, v z = 0 ↔ z = z₀) :
    let vC : C(ℂ, ℂ) := ⟨v, hv⟩
    ∃ (hv₁ : ∀ w : Circle, (vC.comp (circleLoop c r₁)) w ≠ 0)
      (hv₂ : ∀ w : Circle, (vC.comp (circleLoop c r₂)) w ≠ 0),
      relativeWinding (circleTangent r₂) (vC.comp (circleLoop c r₂))
          (circleTangent_ne_zero hr₂.ne') hv₂ -
        relativeWinding (circleTangent r₁) (vC.comp (circleLoop c r₁))
          (circleTangent_ne_zero hr₁.ne') hv₁ =
      vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex
        (v := fun x : ℂ ↦ (v x : TangentSpace 𝓘(ℝ, ℂ) x))
        (continuous_totalSpaceMk_model hv) z₀ := by
  intro vC
  have hr₁₂ : r₁ ≤ r₂ := by
    by_contra! hlt
    exact hz₀_not_closed (closedBall_subset_closedBall hlt.le (ball_subset_closedBall hz₀_ball))
  have hv₁ : ∀ w : Circle, (vC.comp (circleLoop c r₁)) w ≠ 0 := fun w h0 ↦ by
    have hmem : circleLoop c r₁ w ∈ closedBall c r₁ :=
      mem_closedBall_iff_norm.2 (norm_add_mul_circle c hr₁.le w).le
    exact hz₀_not_closed ((hz₀_unique _ (closedBall_subset_closedBall hr₁₂ hmem)).1 h0 ▸ hmem)
  have hv₂ : ∀ w : Circle, (vC.comp (circleLoop c r₂)) w ≠ 0 := fun w h0 ↦ by
    have hmem : circleLoop c r₂ w ∈ closedBall c r₂ :=
      mem_closedBall_iff_norm.2 (norm_add_mul_circle c hr₂.le w).le
    have hnorm : ‖z₀ - c‖ = r₂ := (hz₀_unique _ hmem).1 h0 ▸ norm_add_mul_circle c hr₂.le w
    linarith [mem_ball_iff_norm.1 hz₀_ball]
  refine ⟨hv₁, hv₂, ?_⟩
  have hw₁ : relativeWinding (circleTangent r₁) (vC.comp (circleLoop c r₁))
      (circleTangent_ne_zero hr₁.ne') hv₁ = -1 := by
    have hZ₁ : ∀ z ∈ closedBall c r₁, z ∈ (∅ : Finset ℂ) ↔ v z = 0 := fun z hz ↦ by
      simp only [Finset.notMem_empty, false_iff]
      exact fun h0 ↦
        hz₀_not_closed ((hz₀_unique z (closedBall_subset_closedBall hr₁₂ hz)).1 h0 ▸ hz)
    simpa using relativeWinding_circle_eq_vectorFieldIndex_sub_one hv c hr₁ hZ₁
      (fun _ h ↦ False.elim (Finset.notMem_empty _ h)) hv₁
  have hw₂ : relativeWinding (circleTangent r₂) (vC.comp (circleLoop c r₂))
      (circleTangent_ne_zero hr₂.ne') hv₂ =
      vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex
        (v := fun x : ℂ ↦ (v x : TangentSpace 𝓘(ℝ, ℂ) x))
        (continuous_totalSpaceMk_model hv) z₀ - 1 := by
    have hZ₂ : ∀ z ∈ closedBall c r₂, z ∈ ({z₀} : Finset ℂ) ↔ v z = 0 := fun z hz ↦ by
      rw [Finset.mem_singleton, hz₀_unique z hz]
    simpa using relativeWinding_circle_eq_vectorFieldIndex_sub_one hv c hr₂ hZ₂
      (fun z hz ↦ (Finset.mem_singleton.1 hz) ▸ hz₀_ball) hv₂
  rw [hw₁, hw₂]; ring

private noncomputable def semicircleTop (u : C(Circle, Circle)) : Path (u 1) (u (-1)) where
  toFun t := u (Circle.exp (π * t))
  continuous_toFun := u.continuous.comp (Circle.exp.continuous.comp
    (continuous_const.mul continuous_subtypeVal))
  source' := by simp
  target' := by
    simp [show Circle.exp π = -1 from Subtype.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])]

private noncomputable def semicircleBot (u : C(Circle, Circle)) : Path (u (-1)) (u 1) where
  toFun t := u (Circle.exp (π + π * t))
  continuous_toFun := u.continuous.comp (Circle.exp.continuous.comp
    (continuous_const.add (continuous_const.mul continuous_subtypeVal)))
  source' := by
    simp [show Circle.exp π = -1 from Subtype.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])]
  target' := by
    have h2pi : π + π * ((1 : I) : ℝ) = 2 * π := by simp; ring
    rw [h2pi, Circle.exp_two_pi]

private lemma circleDegree_mul_two_pi_eq_angleChange_semicircles (u : C(Circle, Circle)) :
    (u.circleDegree : ℝ) * (2 * π) =
      Circle.angleChange (semicircleTop u) + Circle.angleChange (semicircleBot u) := by
  rw [ContinuousMap.circleDegree_def, ← Circle.angleChange_eq_degree_mul,
    ← Circle.angleChange_trans]
  refine Circle.angleChange_congr _ _ fun t ↦ ?_
  rw [Path.map_coe, Function.comp_apply, Circle.expLoop_apply, Path.trans_apply]
  split_ifs <;> simp only [semicircleTop, semicircleBot, Path.coe_mk_mk] <;>
    · congr 1; rw [Circle.exp_eq_exp]; exact ⟨0, by push_cast; ring⟩

private lemma exp_neg_pi_mul_coe (t : ℝ) :
    ((Circle.exp (π * t))⁻¹ : Circle) = -(Circle.exp (π * (1 - t)) : ℂ) := by
  rw [← Circle.exp_neg (π * t), Circle.coe_exp, Circle.coe_exp]
  have h : ((-(π * t) : ℝ) : ℂ) * Complex.I =
      ((π * (1 - t) : ℝ) : ℂ) * Complex.I - π * Complex.I := by push_cast; ring
  rw [h, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]

private lemma exp_pi_mul_coe (t : ℝ) :
    (Circle.exp (π * t) : ℂ) = -(Circle.exp (π + π * t) : ℂ) := by
  rw [Circle.coe_exp, Circle.coe_exp]
  have h : ((π + π * t : ℝ) : ℂ) * Complex.I =
      ((π * t : ℝ) : ℂ) * Complex.I + π * Complex.I := by push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_pi_mul_I]; ring

/-- **Crossing an isolated singularity (disk-crossing version).** If two immersed loops `γ₁, γ₂`
agree on the lower semicircle `{w : Circle | (w : ℂ).im ≤ 0}`, bound a closed disk `closedBall c r`
containing a single isolated zero `z₀` of `v` along the upper semicircle, and have homotopic unit
tangent maps, then their `relativeWinding`s differ by `-vectorFieldIndex ... z₀`. -/
theorem relativeWinding_across_singularity_disk {v : ℂ → ℂ} (hv : Continuous v)
    (c : ℂ) {r : ℝ} (hr : 0 < r) {z₀ : ℂ} (hz₀_ball : z₀ ∈ ball c r)
    (hz₀_unique : ∀ z ∈ closedBall c r, v z = 0 ↔ z = z₀)
    (γ₁ γ₂ γ₁' γ₂' : C(Circle, ℂ)) (hγ₁' : ∀ w, γ₁' w ≠ 0) (hγ₂' : ∀ w, γ₂' w ≠ 0)
    (htan : (unitizeMap γ₁' hγ₁').Homotopic (unitizeMap γ₂' hγ₂'))
    (hlower : ∀ w : Circle, (w : ℂ).im ≤ 0 → γ₁ w = γ₂ w ∧ v (γ₁ w) ≠ 0)
    (hupper : ∀ w : Circle, 0 ≤ (w : ℂ).im →
      γ₁ w = c - (r : ℂ) * (w : ℂ) ∧ γ₂ w = c - (r : ℂ) * ((w⁻¹ : Circle) : ℂ)) :
    let vC : C(ℂ, ℂ) := ⟨v, hv⟩
    ∃ (hv₁ : ∀ w : Circle, (vC.comp γ₁) w ≠ 0)
      (hv₂ : ∀ w : Circle, (vC.comp γ₂) w ≠ 0),
      relativeWinding γ₂' (vC.comp γ₂) hγ₂' hv₂ -
        relativeWinding γ₁' (vC.comp γ₁) hγ₁' hv₁ =
      -vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex
        (v := fun x : ℂ ↦ (v x : TangentSpace 𝓘(ℝ, ℂ) x))
        (continuous_totalSpaceMk_model hv) z₀ := by
  intro vC
  have hv_sphere : ∀ z ∈ sphere c r, v z ≠ 0 := fun z hz h0 ↦ by
    have hnorm : ‖z₀ - c‖ = r := (hz₀_unique z (sphere_subset_closedBall hz)).1 h0 ▸
      mem_sphere_iff_norm.1 hz
    linarith [mem_ball_iff_norm.1 hz₀_ball]
  have hv_upper_ne : ∀ u : Circle, v (c - (r : ℂ) * (u : ℂ)) ≠ 0 := fun u ↦
    hv_sphere _ (mem_sphere_iff_norm.2 (by
      rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.le, Circle.norm_coe, mul_one]))
  have hv₁ : ∀ w : Circle, (vC.comp γ₁) w ≠ 0 := fun w ↦ by
    by_cases him : (w : ℂ).im ≤ 0
    · exact (hlower w him).2
    · rw [ContinuousMap.comp_apply, (hupper w (le_of_not_ge him)).1]; exact hv_upper_ne w
  have hv₂ : ∀ w : Circle, (vC.comp γ₂) w ≠ 0 := fun w ↦ by
    by_cases him : (w : ℂ).im ≤ 0
    · rw [ContinuousMap.comp_apply, ← (hlower w him).1]; exact (hlower w him).2
    · rw [ContinuousMap.comp_apply, (hupper w (le_of_not_ge him)).2]; exact hv_upper_ne w⁻¹
  refine ⟨hv₁, hv₂, ?_⟩
  let u₁ := unitizeMap (vC.comp γ₁) hv₁; let u₂ := unitizeMap (vC.comp γ₂) hv₂
  have hv_circ : ∀ w : Circle, (vC.comp (circleLoop c r)) w ≠ 0 := fun w ↦
    hv_sphere _ (mem_sphere_iff_norm.2 (norm_add_mul_circle c hr.le w))
  let uD := unitizeMap (vC.comp (circleLoop c r)) hv_circ
  have huD_deg : uD.circleDegree =
      vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex
        (v := fun x : ℂ ↦ (v x : TangentSpace 𝓘(ℝ, ℂ) x))
        (continuous_totalSpaceMk_model hv) z₀ := by
    have hZ : ∀ z ∈ closedBall c r, z ∈ ({z₀} : Finset ℂ) ↔ v z = 0 := fun z hz ↦ by
      rw [Finset.mem_singleton, hz₀_unique z hz]
    simpa using circleDegree_circle_eq_sum_vectorFieldIndex hv c hr hZ
      (fun z hz ↦ (Finset.mem_singleton.1 hz) ▸ hz₀_ball) uD fun _ ↦ rfl
  have him_nonneg : ∀ t : I, 0 ≤ (Circle.exp (π * t) : ℂ).im := fun t ↦ by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le t.property.1)
      (mul_le_of_le_one_right pi_pos.le t.property.2)
  have him_nonpos : ∀ t : I, (Circle.exp (π + π * t) : ℂ).im ≤ 0 := fun t ↦ by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_add, Real.sin_pi, Real.cos_pi]
    linarith [Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le t.property.1)
      (mul_le_of_le_one_right pi_pos.le t.property.2)]
  have hq_congr : Circle.angleChange (semicircleBot u₁) =
      Circle.angleChange (semicircleBot u₂) :=
    Circle.angleChange_congr _ _ fun t ↦ Subtype.ext <| by
      simp only [semicircleBot, u₁, u₂, Path.coe_mk_mk, coe_unitizeMap, ContinuousMap.comp_apply]
      rw [(hlower _ (him_nonpos t)).1]
  have hp₂_congr : Circle.angleChange (semicircleTop u₂) =
      Circle.angleChange (semicircleTop uD).symm :=
    Circle.angleChange_congr _ _ fun t ↦ Subtype.ext <| by
      simp only [semicircleTop, u₂, uD, Path.symm_apply, Path.coe_mk_mk, coe_unitizeMap,
        ContinuousMap.comp_apply]
      rw [(hupper _ (him_nonneg t)).2, exp_neg_pi_mul_coe,
        show c - (r : ℂ) * -(Circle.exp (π * (1 - (t : ℝ))) : ℂ) =
          circleLoop c r (Circle.exp (π * (1 - (t : ℝ)))) by rw [circleLoop_apply]; ring]; rfl
  have hp₁_congr : Circle.angleChange (semicircleTop u₁) =
      Circle.angleChange (semicircleBot uD) :=
    Circle.angleChange_congr _ _ fun t ↦ Subtype.ext <| by
      simp only [semicircleTop, semicircleBot, u₁, uD, Path.coe_mk_mk, coe_unitizeMap,
        ContinuousMap.comp_apply]
      rw [(hupper _ (him_nonneg t)).1, exp_pi_mul_coe,
        show c - (r : ℂ) * -(Circle.exp (π + π * (t : ℝ)) : ℂ) =
          circleLoop c r (Circle.exp (π + π * (t : ℝ))) by rw [circleLoop_apply]; ring]
  have hp : (2 * π : ℝ) ≠ 0 := by positivity
  have hu_diff : (u₂.circleDegree - u₁.circleDegree : ℤ) = -uD.circleDegree := by
    have hmul : ((u₂.circleDegree - u₁.circleDegree : ℤ) : ℝ) * (2 * π) =
        ((-uD.circleDegree : ℤ) : ℝ) * (2 * π) := by
      push_cast
      have h1 := circleDegree_mul_two_pi_eq_angleChange_semicircles u₁
      have h2 := circleDegree_mul_two_pi_eq_angleChange_semicircles u₂
      have hD := circleDegree_mul_two_pi_eq_angleChange_semicircles uD
      rw [hp₁_congr] at h1; rw [hp₂_congr, Circle.angleChange_symm] at h2; linarith
    exact_mod_cast mul_right_cancel₀ hp hmul
  rw [relativeWinding_eq_circleDegree_sub, relativeWinding_eq_circleDegree_sub,
    ContinuousMap.circleDegree_eq_of_homotopic htan]
  change (u₂.circleDegree - (unitizeMap γ₂' hγ₂').circleDegree) -
      (u₁.circleDegree - (unitizeMap γ₂' hγ₂').circleDegree) = _
  linarith [hu_diff, huD_deg]

/-- If two relative windings differ by `±k` with `Even k`, their `loopSpinSign`s are equal. -/
theorem loopSpinSign_eq_of_sub_eq_even {w₁ w₂ k : ℤ} (hk : Even k)
    (hdiff : w₂ - w₁ = k ∨ w₂ - w₁ = -k) : loopSpinSign w₂ = loopSpinSign w₁ := by
  have hw₂ : w₂ = w₁ + (w₂ - w₁) := by ring
  rw [hw₂, loopSpinSign_add]; rcases hk with ⟨m, rfl⟩
  have heven : loopSpinSign (w₂ - w₁) = -1 := by
    rcases hdiff with h | h <;> rw [h, loopSpinSign_def, pow_add, pow_one]
    · rw [show m + m = 2 * m by ring, neg_one_pow_natAbs_eq]; simp
    · rw [show -(m + m) = 2 * (-m) by ring, neg_one_pow_natAbs_eq]; simp
  rw [heven]; ring

/-- If two relative windings differ by `±k` with `Even k`, then `(-1 : ℤ) ^ w₂.natAbs =
(-1 : ℤ) ^ w₁.natAbs` and `Even w₂ ↔ Even w₁`. -/
theorem neg_one_pow_natAbs_eq_of_sub_eq_even {w₁ w₂ k : ℤ} (hk : Even k)
    (hdiff : w₂ - w₁ = k ∨ w₂ - w₁ = -k) :
    (-1 : ℤ) ^ w₂.natAbs = (-1 : ℤ) ^ w₁.natAbs ∧ (Even w₂ ↔ Even w₁) := by
  have hspin := loopSpinSign_eq_of_sub_eq_even hk hdiff
  simp only [loopSpinSign_def, pow_add, pow_one] at hspin
  refine ⟨mul_left_cancel₀ (by decide : (-1 : ℤ) ≠ 0) hspin, ?_⟩
  rcases hk with ⟨m, rfl⟩; rw [Int.even_iff, Int.even_iff]; rcases hdiff with h | h <;> omega

/-- Spin-sign and parity invariance across an even-index singularity (annulus version). -/
theorem loopSpinSign_relativeWinding_across_singularity_of_even {v : ℂ → ℂ} (hv : Continuous v)
    (c : ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {z₀ : ℂ} (hz₀_ball : z₀ ∈ ball c r₂) (hz₀_not_closed : z₀ ∉ closedBall c r₁)
    (hz₀_unique : ∀ z ∈ closedBall c r₂, v z = 0 ↔ z = z₀)
    (heven : Even (vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex
      (v := fun x : ℂ ↦ (v x : TangentSpace 𝓘(ℝ, ℂ) x))
      (continuous_totalSpaceMk_model hv) z₀)) :
    let vC : C(ℂ, ℂ) := ⟨v, hv⟩
    ∃ (hv₁ : ∀ w : Circle, (vC.comp (circleLoop c r₁)) w ≠ 0)
      (hv₂ : ∀ w : Circle, (vC.comp (circleLoop c r₂)) w ≠ 0),
      (-1 : ℤ) ^ (relativeWinding (circleTangent r₂) (vC.comp (circleLoop c r₂))
        (circleTangent_ne_zero hr₂.ne') hv₂).natAbs =
      (-1 : ℤ) ^ (relativeWinding (circleTangent r₁) (vC.comp (circleLoop c r₁))
        (circleTangent_ne_zero hr₁.ne') hv₁).natAbs := by
  obtain ⟨hv₁, hv₂, hdiff⟩ := relativeWinding_across_singularity hv c hr₁ hr₂ hz₀_ball
    hz₀_not_closed hz₀_unique
  exact ⟨hv₁, hv₂, (neg_one_pow_natAbs_eq_of_sub_eq_even heven (Or.inl hdiff)).1⟩

end RelativeWinding

end

end PaperLib.PoincareHopf

/-! ### Part 2: Spin quadratic refinements on `ZMod 2`-alternating spaces, `H^1` torsor,
orthogonality, and Arf invariant -/

namespace PaperLib.SpinStructure

open Module
open scoped Matrix

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

section QuadraticRefinementDefs

variable {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]

/-- A **quadratic refinement** of a `ZMod 2`-bilinear form `B : LinearMap.BilinForm (ZMod 2) H` is
a map `q : H → ZMod 2` satisfying `q (x + y) = q x + q y + B x y` for all `x, y : H`. -/
@[ext]
structure QuadraticRefinement (B : LinearMap.BilinForm (ZMod 2) H) where
  /-- Underlying `ZMod 2`-valued function of the quadratic refinement. -/
  toFun : H → ZMod 2
  /-- Quadratic refinement identity `q (x + y) = q x + q y + B x y`. -/
  map_add' : ∀ x y : H, toFun (x + y) = toFun x + toFun y + B x y

namespace QuadraticRefinement

variable {B : LinearMap.BilinForm (ZMod 2) H}

instance instFunLike : FunLike (QuadraticRefinement B) H (ZMod 2) where
  coe := QuadraticRefinement.toFun
  coe_injective q₁ q₂ h := by cases q₁; cases q₂; congr

@[simp]
theorem coe_mk (f : H → ZMod 2) (hf : ∀ x y : H, f (x + y) = f x + f y + B x y) :
    ((⟨f, hf⟩ : QuadraticRefinement B) : H → ZMod 2) = f := (rfl)

@[simp]
theorem mk_apply (f : H → ZMod 2) (hf : ∀ x y : H, f (x + y) = f x + f y + B x y) (x : H) :
    (⟨f, hf⟩ : QuadraticRefinement B) x = f x := (rfl)

@[simp]
theorem map_add (q : QuadraticRefinement B) (x y : H) : q (x + y) = q x + q y + B x y :=
  q.map_add' x y

@[simp]
theorem map_zero (q : QuadraticRefinement B) : q 0 = 0 := by
  have h := q.map_add 0 0; simp only [add_zero, LinearMap.map_zero₂] at h
  rcases zmod2_eq_zero_or_one (q 0) with h0 | h0 <;> [exact h0; exact absurd (h0 ▸ h) (by decide)]

private lemma zmod2_neg_vec (x : H) : -x = x := by
  rw [← neg_one_smul (ZMod 2) x, show (-1 : ZMod 2) = 1 by decide, one_smul]

private lemma zmod2_add_self_vec (x : H) : x + x = 0 := by
  rw [← one_smul (ZMod 2) x, ← add_smul, show (1 + 1 : ZMod 2) = 0 by decide, zero_smul]

@[simp]
theorem map_neg (q : QuadraticRefinement B) (x : H) : q (-x) = q x := by rw [zmod2_neg_vec]

theorem map_sub (q : QuadraticRefinement B) (x y : H) : q (x - y) = q x + q y + B x y := by
  rw [sub_eq_add_neg, q.map_add, q.map_neg, _root_.map_neg, show -B x y = B x y by
    rcases zmod2_eq_zero_or_one (B x y) with h | h <;> rw [h] <;> decide]

/-- Addition of a `ZMod 2`-linear functional `a : H →ₗ[ZMod 2] ZMod 2` to a quadratic refinement
`q : QuadraticRefinement B` via `(a +ᵥ q) x = q x + a x`. -/
instance instAddAction : AddAction (H →ₗ[ZMod 2] ZMod 2) (QuadraticRefinement B) where
  vadd a q :=
    { toFun := fun x ↦ q x + a x
      map_add' := fun x y ↦ by rw [q.map_add, _root_.map_add]; ring }
  zero_vadd q := DFunLike.ext _ _ fun x ↦ by
    change q x + (0 : H →ₗ[ZMod 2] ZMod 2) x = q x; rw [LinearMap.zero_apply, add_zero]
  add_vadd a b q := DFunLike.ext _ _ fun x ↦ by
    change q x + (a + b) x = (q x + b x) + a x; rw [LinearMap.add_apply]; ring

@[simp]
theorem vadd_apply (a : H →ₗ[ZMod 2] ZMod 2) (q : QuadraticRefinement B) (x : H) :
    (a +ᵥ q) x = q x + a x := (rfl)

/-- Subtraction of two quadratic refinements of `B`, producing a linear functional in
`H →ₗ[ZMod 2] ZMod 2`. -/
instance instVSub : VSub (H →ₗ[ZMod 2] ZMod 2) (QuadraticRefinement B) where
  vsub q₁ q₂ :=
    { toFun := fun x ↦ q₁ x - q₂ x
      map_add' := fun x y ↦ by rw [q₁.map_add, q₂.map_add]; ring
      map_smul' := fun c x ↦ by
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · rw [zero_smul, q₁.map_zero, q₂.map_zero, sub_zero]; dsimp; rw [zero_mul]
        · rw [one_smul]; dsimp; rw [one_mul] }

@[simp]
theorem vsub_apply (q₁ q₂ : QuadraticRefinement B) (x : H) : (q₁ -ᵥ q₂) x = q₁ x - q₂ x := (rfl)

@[simp]
theorem vsub_vadd (q₁ q₂ : QuadraticRefinement B) : (q₁ -ᵥ q₂) +ᵥ q₂ = q₁ :=
  DFunLike.ext _ _ fun x ↦ by rw [vadd_apply, vsub_apply]; ring

@[simp]
theorem vadd_vsub (a : H →ₗ[ZMod 2] ZMod 2) (q : QuadraticRefinement B) : (a +ᵥ q) -ᵥ q = a := by
  ext x; rw [vsub_apply, vadd_apply]; ring

private lemma bilin_symm_zmod2 (hB_alt : B.IsAlt) (u v : H) : B u v = B v u := by
  rw [← hB_alt.neg_eq v u]; rcases zmod2_eq_zero_or_one (B v u) with h | h <;> rw [h] <;> decide

/-- Every alternating bilinear form `B` on a finite-dimensional `ZMod 2`-module admits at least
one quadratic refinement. -/
theorem exists_quadraticRefinement [FiniteDimensional (ZMod 2) H] (hB_alt : B.IsAlt) :
    Nonempty (QuadraticRefinement B) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let n := Module.finrank (ZMod 2) H; let b : Basis (Fin n) (ZMod 2) H := Module.finBasis (ZMod 2) H
  refine ⟨⟨fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
      if i < j then B (b i) (b j) * (b.repr x i * b.repr x j) else 0, fun x y ↦ ?_⟩⟩
  have hxy : ∀ i j : Fin n,
      (if i < j then B (b i) (b j) * (b.repr (x + y) i * b.repr (x + y) j) else 0) =
      (if i < j then B (b i) (b j) * (b.repr x i * b.repr x j) else 0) +
      (if i < j then B (b i) (b j) * (b.repr y i * b.repr y j) else 0) +
      (if i < j then B (b i) (b j) * (b.repr x i * b.repr y j + b.repr y i * b.repr x j)
        else 0) := fun i j ↦ by
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte, _root_.map_add, add_apply]; ring
    · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hij), ite_eq_right_iff.2 (fun h ↦ absurd h hij),
        ite_eq_right_iff.2 (fun h ↦ absurd h hij), ite_eq_right_iff.2 (fun h ↦ absurd h hij)]; ring
  simp_rw [hxy]
  rw [Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_add_distrib), Finset.sum_add_distrib,
    Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_add_distrib), Finset.sum_add_distrib]; congr 1
  have hBxy : B x y = ∑ i : Fin n, ∑ j : Fin n, B (b i) (b j) * (b.repr x i * b.repr y j) := by
    conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [hBxy]
  have hsplit : ∀ i j : Fin n, B (b i) (b j) * (b.repr x i * b.repr y j) =
      (if i < j then B (b i) (b j) * (b.repr x i * b.repr y j) else 0) +
      (if j < i then B (b j) (b i) * (b.repr x i * b.repr y j) else 0) := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [ite_eq_left_iff.2 (by omega), ite_eq_right_iff.2 (by omega), add_zero]
    · rw [hB_alt (b i), zero_mul, ite_eq_right_iff.2 (by omega), zero_add]
    · rw [ite_eq_right_iff.2 (by omega), ite_eq_left_iff.2 (by omega), zero_add,
        bilin_symm_zmod2 hB_alt (b i) (b j)]
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j,
    Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_add_distrib), Finset.sum_add_distrib]
  have hswap : (∑ i : Fin n, ∑ j : Fin n,
        if j < i then B (b j) (b i) * (b.repr x i * b.repr y j) else 0) =
      (∑ i : Fin n, ∑ j : Fin n,
        if i < j then B (b i) (b j) * (b.repr y i * b.repr x j) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
  rw [hswap, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring

/-- Explicit `AddTorsor (H →ₗ[ZMod 2] ZMod 2) (QuadraticRefinement B)` structure from
`hB_alt : B.IsAlt`. -/
@[instance_reducible]
noncomputable def addTorsor [FiniteDimensional (ZMod 2) H] (hB_alt : B.IsAlt) :
    AddTorsor (H →ₗ[ZMod 2] ZMod 2) (QuadraticRefinement B) where
  nonempty := exists_quadraticRefinement hB_alt
  vsub_vadd' := vsub_vadd
  vadd_vsub' := vadd_vsub

/-- Typeclass `AddTorsor` instance on `QuadraticRefinement B` when `[Fact B.IsAlt]` is in
context. -/
noncomputable instance instAddTorsor [FiniteDimensional (ZMod 2) H] [Fact B.IsAlt] :
    AddTorsor (H →ₗ[ZMod 2] ZMod 2) (QuadraticRefinement B) := addTorsor Fact.out

noncomputable instance instFintype [Finite H] : Fintype (QuadraticRefinement B) :=
  have : Finite (QuadraticRefinement B) := Finite.of_injective _ DFunLike.coe_injective
  Fintype.ofFinite _

noncomputable instance instDecidableEq : DecidableEq (QuadraticRefinement B) := Classical.decEq _

/-- Affine equivalence `(H →ₗ[ZMod 2] ZMod 2) ≃ QuadraticRefinement B` induced by a base
quadratic refinement `q₀`. -/
def equivDual (q₀ : QuadraticRefinement B) : (H →ₗ[ZMod 2] ZMod 2) ≃ QuadraticRefinement B where
  toFun a := a +ᵥ q₀
  invFun q := q -ᵥ q₀
  left_inv a := vadd_vsub a q₀
  right_inv q := vsub_vadd q q₀

/-- The number of quadratic refinements of an alternating bilinear form `B` on `H` equals
`Fintype.card H`. -/
theorem card_eq [Fintype H] (hB_alt : B.IsAlt) :
    Fintype.card (QuadraticRefinement B) = Fintype.card H := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨q₀⟩ := exists_quadraticRefinement (H := H) hB_alt
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_congr (equivDual q₀).symm,
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := H →ₗ[ZMod 2] ZMod 2),
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := H), Subspace.dual_finrank_eq]

/-- When `Module.finrank (ZMod 2) H = 2 * g`, there are `2 ^ (2 * g)` quadratic refinements. -/
theorem card_eq_two_pow_two_mul [Finite H] (hB_alt : B.IsAlt) (g : ℕ)
    (hg : Module.finrank (ZMod 2) H = 2 * g) :
    Fintype.card (QuadraticRefinement B) = 2 ^ (2 * g) := by
  let _ := Fintype.ofFinite H; let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [card_eq hB_alt, Module.card_eq_pow_finrank (K := ZMod 2) (V := H), ZMod.card, hg]

end QuadraticRefinement

end QuadraticRefinementDefs

section OrthogonalityAndArf

variable {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]

private lemma neg_one_pow_zmod2_mul {R : Type*} [CommRing R] (u v : ZMod 2) :
    (-1 : R) ^ u.val * (-1 : R) ^ v.val = (-1 : R) ^ (u + v).val := by
  rcases zmod2_eq_zero_or_one u with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one v with rfl | rfl <;>
    simp [ZMod.val_add, ZMod.val_one, ZMod.val_zero]

private lemma neg_one_pow_zmod2_sq {R : Type*} [CommRing R] (u : ZMod 2) :
    (-1 : R) ^ u.val * (-1 : R) ^ u.val = 1 := by
  rcases zmod2_eq_zero_or_one u with rfl | rfl <;> simp [ZMod.val_one, ZMod.val_zero]

/-- For any nonzero `ZMod 2`-linear functional `a : H →ₗ[ZMod 2] ZMod 2`, the character sum
`∑ x : H, (-1 : R) ^ (a x).val` vanishes in every commutative ring `R`. -/
theorem sum_neg_one_pow_linearMap_eq_zero {R : Type*} [CommRing R] [Fintype H]
    (a : H →ₗ[ZMod 2] ZMod 2) (ha : a ≠ 0) :
    ∑ x : H, (-1 : R) ^ (a x).val = 0 := by
  classical
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : H, a x₀ ≠ 0 := by by_contra! h; exact ha (LinearMap.ext h)
  have hx₀1 : a x₀ = 1 := (zmod2_eq_zero_or_one (a x₀)).resolve_left hx₀
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset H) (fun x ↦ a x = 0)]
  have hsum0 : (∑ x ∈ Finset.univ.filter (fun x ↦ a x = 0), (-1 : R) ^ (a x).val) =
      (Finset.univ.filter (fun x ↦ a x = 0)).card • (1 : R) := by
    rw [Finset.sum_congr rfl fun x hx ↦ ?_, Finset.sum_const]
    rw [(Finset.mem_filter.1 hx).2, ZMod.val_zero, pow_zero]
  have hsum1 : (∑ x ∈ Finset.univ.filter (fun x ↦ ¬ a x = 0), (-1 : R) ^ (a x).val) =
      (Finset.univ.filter (fun x ↦ ¬ a x = 0)).card • (-1 : R) := by
    rw [Finset.sum_congr rfl fun x hx ↦ ?_, Finset.sum_const]
    rw [(zmod2_eq_zero_or_one (a x)).resolve_left (Finset.mem_filter.1 hx).2, ZMod.val_one, pow_one]
  have hcard : (Finset.univ.filter (fun x ↦ a x = 0)).card =
      (Finset.univ.filter (fun x ↦ ¬ a x = 0)).card := by
    refine Finset.card_bij (fun x _ ↦ x + x₀) ?_ (fun _ _ _ _ h ↦ add_right_cancel h) ?_
    · intro x hx; rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, by rw [map_add, hx.2, hx₀1, zero_add]; decide⟩
    · intro y hy
      have hy1 : a y = 1 := (zmod2_eq_zero_or_one (a y)).resolve_left (Finset.mem_filter.1 hy).2
      refine ⟨y + x₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [map_add, hy1, hx₀1]; decide
      · rw [add_assoc, QuadraticRefinement.zmod2_add_self_vec, add_zero]
  rw [hsum0, hsum1, hcard, ← smul_add, add_neg_cancel, smul_zero]

/-- Basepoint-free rectangular pairing matrix between quadratic refinements
`η : QuadraticRefinement B` and `ξ : H`, with entry `(-1 : R) ^ (η ξ).val`. -/
noncomputable def spinHomologyMatrix (R : Type*) [CommRing R]
    (B : LinearMap.BilinForm (ZMod 2) H) : Matrix (QuadraticRefinement B) H R :=
  Matrix.of fun η ξ ↦ (-1 : R) ^ (η ξ).val

@[simp]
theorem spinHomologyMatrix_apply (R : Type*) [CommRing R] (B : LinearMap.BilinForm (ZMod 2) H)
    (η : QuadraticRefinement B) (ξ : H) :
    spinHomologyMatrix R B η ξ = (-1 : R) ^ (η ξ).val := (rfl)

/-- Row orthogonality of `spinHomologyMatrix`: distinct quadratic refinements `η ≠ η'` have
orthogonal rows over any commutative ring `R`. -/
theorem spinHomologyMatrix_row_orthogonal (R : Type*) [CommRing R] [Fintype H]
    (B : LinearMap.BilinForm (ZMod 2) H) {η η' : QuadraticRefinement B} (hne : η ≠ η') :
    ∑ ξ : H, spinHomologyMatrix R B η ξ * spinHomologyMatrix R B η' ξ = 0 := by
  let a : H →ₗ[ZMod 2] ZMod 2 := η' -ᵥ η
  have ha : a ≠ 0 := fun h0 ↦ hne <| by
    have h := QuadraticRefinement.vsub_vadd η' η
    change a +ᵥ η = η' at h; rw [h0, zero_vadd] at h; exact h
  have hterm : ∀ ξ : H, (-1 : R) ^ (η ξ).val * (-1 : R) ^ (η' ξ).val = (-1 : R) ^ (a ξ).val := by
    intro ξ; rw [neg_one_pow_zmod2_mul]; congr 2; simp only [a, QuadraticRefinement.vsub_apply]
    rcases zmod2_eq_zero_or_one (η ξ) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (η' ξ) with h2 | h2 <;> rw [h1, h2] <;> decide
  simp only [spinHomologyMatrix_apply]; simp_rw [hterm]
  exact sum_neg_one_pow_linearMap_eq_zero a ha

/-- `A * Aᵀ = (Fintype.card H : R) • 1` for `A = spinHomologyMatrix R B`. -/
theorem spinHomologyMatrix_mul_transpose (R : Type*) [CommRing R] [Fintype H]
    (B : LinearMap.BilinForm (ZMod 2) H) :
    spinHomologyMatrix R B * (spinHomologyMatrix R B)ᵀ = (Fintype.card H : R) • 1 := by
  ext η η'; simp only [Matrix.mul_apply, Matrix.transpose_apply, spinHomologyMatrix_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs with h
  · subst h; simp [neg_one_pow_zmod2_sq]
  · rw [mul_zero]; exact spinHomologyMatrix_row_orthogonal R B h

/-- Canonical torsor bijection `QuadraticRefinement B ≃ H` determined by a nondegenerate
bilinear form `B` and a reference quadratic refinement `η₀`. -/
noncomputable def toHomology [FiniteDimensional (ZMod 2) H] {B : LinearMap.BilinForm (ZMod 2) H}
    (hB_nd : B.Nondegenerate) (η₀ : QuadraticRefinement B) : QuadraticRefinement B ≃ H :=
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  (QuadraticRefinement.equivDual η₀).symm.trans (B.toDual hB_nd).toEquiv.symm

@[simp]
theorem toHomology_apply [FiniteDimensional (ZMod 2) H] {B : LinearMap.BilinForm (ZMod 2) H}
    (hB_nd : B.Nondegenerate) (η₀ ξ : QuadraticRefinement B) :
    toHomology hB_nd η₀ ξ =
      let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; (B.toDual hB_nd).symm (ξ -ᵥ η₀) := (rfl)

/-- If `w : H` represents `ξ -ᵥ η₀` under `B` (`∀ v, B w v = ξ v - η₀ v`), then
`toHomology hB_nd η₀ ξ = w`. -/
theorem toHomology_eq_of_forall_apply_eq [FiniteDimensional (ZMod 2) H]
    {B : LinearMap.BilinForm (ZMod 2) H} (hB_nd : B.Nondegenerate)
    {η₀ ξ : QuadraticRefinement B} {w : H} (hw : ∀ v : H, B w v = ξ v - η₀ v) :
    toHomology hB_nd η₀ ξ = w := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply (B.toDual hB_nd).injective; ext v; rw [toHomology_apply, LinearEquiv.apply_symm_apply,
    LinearMap.BilinForm.toDual_def, QuadraticRefinement.vsub_apply, hw v]

/-- Square spin pairing matrix `Matrix (QuadraticRefinement B) (QuadraticRefinement B) R`
associated with a nondegenerate bilinear form `B` and reference quadratic refinement `η₀`,
with `(η, ξ)` entry `(-1 : R) ^ (η (toHomology hB_nd η₀ ξ)).val`. -/
noncomputable def spinPairingMatrix (R : Type*) [CommRing R] [FiniteDimensional (ZMod 2) H]
    {B : LinearMap.BilinForm (ZMod 2) H} (hB_nd : B.Nondegenerate) (η₀ : QuadraticRefinement B) :
    Matrix (QuadraticRefinement B) (QuadraticRefinement B) R :=
  Matrix.of fun η ξ ↦ (-1 : R) ^ (η (toHomology hB_nd η₀ ξ)).val

@[simp]
theorem spinPairingMatrix_apply (R : Type*) [CommRing R] [FiniteDimensional (ZMod 2) H]
    {B : LinearMap.BilinForm (ZMod 2) H} (hB_nd : B.Nondegenerate)
    (η₀ η ξ : QuadraticRefinement B) :
    spinPairingMatrix R hB_nd η₀ η ξ = (-1 : R) ^ (η (toHomology hB_nd η₀ ξ)).val := (rfl)

/-- Row orthogonality of `spinPairingMatrix`: for `η ≠ η'`, `∑ ξ, A η ξ * A η' ξ = 0`. -/
theorem spinPairingMatrix_row_orthogonal (R : Type*) [CommRing R] [Finite H]
    {B : LinearMap.BilinForm (ZMod 2) H} (hB_nd : B.Nondegenerate)
    (η₀ : QuadraticRefinement B) {η η' : QuadraticRefinement B} (hne : η ≠ η') :
    ∑ ξ : QuadraticRefinement B,
      spinPairingMatrix R hB_nd η₀ η ξ * spinPairingMatrix R hB_nd η₀ η' ξ = 0 := by
  let _ := Fintype.ofFinite H; simp only [spinPairingMatrix_apply]
  rw [Fintype.sum_equiv (toHomology hB_nd η₀) _
    (fun x : H ↦ (-1 : R) ^ (η x).val * (-1 : R) ^ (η' x).val) (fun _ ↦ rfl)]
  exact spinHomologyMatrix_row_orthogonal R B hne

/-- `A * Aᵀ = (Fintype.card H : R) • 1` for `A = spinPairingMatrix R hB_nd η₀`. -/
theorem spinPairingMatrix_mul_transpose (R : Type*) [CommRing R] [Fintype H]
    {B : LinearMap.BilinForm (ZMod 2) H} (hB_nd : B.Nondegenerate)
    (η₀ : QuadraticRefinement B) :
    spinPairingMatrix R hB_nd η₀ * (spinPairingMatrix R hB_nd η₀)ᵀ = (Fintype.card H : R) • 1 := by
  ext η η'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  split_ifs with h
  · subst h; rw [mul_one]; simp only [spinPairingMatrix_apply]
    rw [Fintype.sum_equiv (toHomology hB_nd η₀) _
      (fun x : H ↦ (-1 : R) ^ (η x).val * (-1 : R) ^ (η x).val) (fun _ ↦ rfl)]
    simp [neg_one_pow_zmod2_sq]
  · rw [mul_zero]; exact spinPairingMatrix_row_orthogonal R hB_nd η₀ h

private lemma isUnit_card_of_isUnit_two {R : Type*} [CommRing R] [Fintype H]
    (h2 : IsUnit (2 : R)) : IsUnit (Fintype.card H : R) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := H), ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
  exact h2.pow _

/-- Explicit inverse formula for `spinPairingMatrix` over any commutative ring `R` in which
`2` is a unit (`IsUnit (2 : R)`). -/
theorem spinPairingMatrix_inv_apply_commRing (R : Type*) [CommRing R] [Fintype H]
    {B : LinearMap.BilinForm (ZMod 2) H} (hB_nd : B.Nondegenerate)
    (η₀ : QuadraticRefinement B) (h2 : IsUnit (2 : R)) (ξ η : QuadraticRefinement B) :
    (spinPairingMatrix R hB_nd η₀)⁻¹ ξ η =
      Ring.inverse (Fintype.card H : R) * (-1 : R) ^ (η (toHomology hB_nd η₀ ξ)).val := by
  let A := spinPairingMatrix R hB_nd η₀
  have hcard : IsUnit (Fintype.card H : R) := isUnit_card_of_isUnit_two (H := H) h2
  have hmul : A * (Ring.inverse (Fintype.card H : R) • Aᵀ) = 1 := by
    rw [Matrix.mul_smul, spinPairingMatrix_mul_transpose, smul_smul,
      Ring.inverse_mul_cancel _ hcard, one_smul]
  have hinv : A⁻¹ = Ring.inverse (Fintype.card H : R) • Aᵀ := Matrix.inv_eq_right_inv hmul
  change (A⁻¹) ξ η = _; rw [hinv, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]; rfl

/-- Explicit inverse formula for `spinPairingMatrix` over a field `R` with `IsUnit (2 : R)`
(such as `ℚ`, `ℝ`, or `ℂ`). -/
theorem spinPairingMatrix_inv_apply (R : Type*) [Field R] [Fintype H]
    {B : LinearMap.BilinForm (ZMod 2) H} (hB_nd : B.Nondegenerate)
    (η₀ : QuadraticRefinement B) (h2 : IsUnit (2 : R)) (ξ η : QuadraticRefinement B) :
    (spinPairingMatrix R hB_nd η₀)⁻¹ ξ η =
      (Fintype.card H : R)⁻¹ * (-1 : R) ^ (η (toHomology hB_nd η₀ ξ)).val := by
  rw [spinPairingMatrix_inv_apply_commRing R hB_nd η₀ h2 ξ η, Ring.inverse_eq_inv]

/-- The **Arf Gauss sum** `∑ ξ : H, (-1 : ℤ) ^ (η ξ).val` of a quadratic refinement `η`. -/
def arfGaussSum [Fintype H] {B : LinearMap.BilinForm (ZMod 2) H} (η : QuadraticRefinement B) : ℤ :=
  ∑ ξ : H, (-1 : ℤ) ^ (η ξ).val

/-- Definitional unfolding of `PaperLib.SpinStructure.arfGaussSum`. -/
theorem arfGaussSum_def [Fintype H] {B : LinearMap.BilinForm (ZMod 2) H}
    (η : QuadraticRefinement B) : arfGaussSum η = ∑ ξ : H, (-1 : ℤ) ^ (η ξ).val := (rfl)

/-- **Gauss sum square identity.** For any nondegenerate alternating bilinear form `B` over `ZMod 2`
and any quadratic refinement `η`, `(arfGaussSum η) ^ 2 = Fintype.card H`. -/
theorem arfGaussSum_sq [Fintype H] {B : LinearMap.BilinForm (ZMod 2) H}
    (hB_alt : B.IsAlt) (hB_nd : B.Nondegenerate) (η : QuadraticRefinement B) :
    (arfGaussSum η) ^ 2 = (Fintype.card H : ℤ) := by
  classical
  rw [arfGaussSum_def, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have hshift : ∀ x : H,
      (∑ y : H, (-1 : ℤ) ^ (η x).val * (-1 : ℤ) ^ (η y).val) =
      (∑ z : H, (-1 : ℤ) ^ (η z).val * (-1 : ℤ) ^ (B x z).val) := fun x ↦ by
    refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y ↦ ?_
    simp only [Equiv.coe_addLeft]; rw [neg_one_pow_zmod2_mul, neg_one_pow_zmod2_mul]; congr 2
    rw [η.map_add x y, map_add, hB_alt x, zero_add]
    rcases zmod2_eq_zero_or_one (η x) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (η y) with h2 | h2 <;>
      rcases zmod2_eq_zero_or_one (B x y) with h3 | h3 <;> rw [h1, h2, h3] <;> decide
  simp_rw [hshift]; rw [Finset.sum_comm]
  have hinner : ∀ z : H,
      (∑ x : H, (-1 : ℤ) ^ (η z).val * (-1 : ℤ) ^ (B x z).val) =
      if z = 0 then (Fintype.card H : ℤ) else 0 := fun z ↦ by
    rw [← Finset.mul_sum]; split_ifs with hz
    · subst hz; simp
    · have hφ : B.flip z ≠ 0 := fun h0 ↦ hz <| hB_nd.2 z fun x ↦ by
        simpa using LinearMap.congr_fun h0 x
      have hsum := sum_neg_one_pow_linearMap_eq_zero (R := ℤ) (B.flip z) hφ
      change (∑ x : H, (-1 : ℤ) ^ (B x z).val) = 0 at hsum; rw [hsum, mul_zero]
  simp_rw [hinner]; exact Fintype.sum_ite_eq' (0 : H) (fun _ ↦ (Fintype.card H : ℤ))

/-- The normalized **Arf invariant** `(⅟(2 : R)) ^ g * (arfGaussSum η : R)` in a commutative
ring `R` with `[Invertible (2 : R)]`, where `Module.finrank (ZMod 2) H = 2 * g`. -/
def arfInvariant (R : Type*) [CommRing R] [Invertible (2 : R)] [Fintype H]
    {B : LinearMap.BilinForm (ZMod 2) H} (g : ℕ) (η : QuadraticRefinement B) : R :=
  (⅟(2 : R)) ^ g * (arfGaussSum η : R)

/-- Definitional unfolding of `PaperLib.SpinStructure.arfInvariant`. -/
theorem arfInvariant_def (R : Type*) [CommRing R] [Invertible (2 : R)] [Fintype H]
    {B : LinearMap.BilinForm (ZMod 2) H} (g : ℕ) (η : QuadraticRefinement B) :
    arfInvariant R g η = (⅟(2 : R)) ^ g * (arfGaussSum η : R) := (rfl)

/-- The square of the Arf invariant equals `1`. -/
theorem arfInvariant_sq_eq_one (R : Type*) [CommRing R] [Invertible (2 : R)] [Fintype H]
    {B : LinearMap.BilinForm (ZMod 2) H} (hB_alt : B.IsAlt) (hB_nd : B.Nondegenerate)
    (g : ℕ) (hg : Module.finrank (ZMod 2) H = 2 * g) (η : QuadraticRefinement B) :
    (arfInvariant R g η) ^ 2 = 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [arfInvariant_def, mul_pow, ← Int.cast_pow, arfGaussSum_sq hB_alt hB_nd η]
  have hcard : (Fintype.card H : R) = (2 : R) ^ (2 * g) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := H), ZMod.card, hg]; push_cast; rfl
  rw [Int.cast_natCast, hcard, ← pow_mul, mul_comm g 2, ← mul_pow, invOf_mul_self, one_pow]

/-- **Sign dichotomy of the Arf invariant.** Over a domain `R` with `[Invertible (2 : R)]`,
every quadratic refinement `η` satisfies `arfInvariant R g η = 1 ∨ arfInvariant R g η = -1`. -/
theorem arfInvariant_eq_one_or_neg_one (R : Type*) [CommRing R] [IsDomain R] [Invertible (2 : R)]
    [Fintype H] {B : LinearMap.BilinForm (ZMod 2) H} (hB_alt : B.IsAlt) (hB_nd : B.Nondegenerate)
    (g : ℕ) (hg : Module.finrank (ZMod 2) H = 2 * g) (η : QuadraticRefinement B) :
    arfInvariant R g η = 1 ∨ arfInvariant R g η = -1 :=
  sq_eq_one_iff.1 (arfInvariant_sq_eq_one R hB_alt hB_nd g hg η)

end OrthogonalityAndArf

/-! #### Instantiation on the 2-torus symplectic space `(ZMod 2) × (ZMod 2)` -/

section TorusExample

/-- Standard symplectic intersection form on `H₁(T²; ZMod 2) ≃ (ZMod 2) × (ZMod 2)`. -/
def torusSymplecticForm : LinearMap.BilinForm (ZMod 2) (ZMod 2 × ZMod 2) :=
  LinearMap.mk₂ (ZMod 2) (fun u v ↦ u.1 * v.2 - u.2 * v.1)
    (by decide) (by decide) (by decide) (by decide)

@[simp]
theorem torusSymplecticForm_apply (u v : ZMod 2 × ZMod 2) :
    torusSymplecticForm u v = u.1 * v.2 - u.2 * v.1 := (rfl)

/-- `torusSymplecticForm` is alternating. -/
theorem torusSymplecticForm_isAlt : torusSymplecticForm.IsAlt := fun ⟨x, y⟩ ↦ by simp [mul_comm]

local instance instFactIsAltTorusSymplecticForm : Fact torusSymplecticForm.IsAlt :=
  ⟨torusSymplecticForm_isAlt⟩

/-- `torusSymplecticForm` is nondegenerate. -/
theorem torusSymplecticForm_nondegenerate : torusSymplecticForm.Nondegenerate := by
  refine ⟨fun ⟨x, y⟩ h ↦ ?_, fun ⟨x, y⟩ h ↦ ?_⟩
  · have h1 := h (0, 1); have h2 := h (1, 0)
    simp only [torusSymplecticForm_apply, mul_one, mul_zero, sub_zero, zero_sub] at h1 h2
    ext <;> [exact h1; rcases zmod2_eq_zero_or_one y with rfl | rfl <;> simp_all]
  · have h1 := h (1, 0); have h2 := h (0, 1)
    simp only [torusSymplecticForm_apply, one_mul, zero_mul, sub_zero, zero_sub] at h1 h2
    ext <;> [rcases zmod2_eq_zero_or_one x with rfl | rfl <;> simp_all; exact h1]

/-- Periodic/Periodic (`P/P`) odd spin structure on `T²`: `q(x, y) = x + y + x * y`. -/
def torusSpinPP : QuadraticRefinement torusSymplecticForm :=
  ⟨fun u ↦ u.1 + u.2 + u.1 * u.2, by decide⟩

/-- Periodic/Anti-Periodic (`P/AP`) even spin structure on `T²`: `q(x, y) = x + x * y`. -/
def torusSpinPAP : QuadraticRefinement torusSymplecticForm :=
  ⟨fun u ↦ u.1 + u.1 * u.2, by decide⟩

/-- Anti-Periodic/Periodic (`AP/P`) even spin structure on `T²`: `q(x, y) = y + x * y`. -/
def torusSpinAPP : QuadraticRefinement torusSymplecticForm :=
  ⟨fun u ↦ u.2 + u.1 * u.2, by decide⟩

/-- Anti-Periodic/Anti-Periodic (`AP/AP`) even spin structure on `T²`: `q(x, y) = x * y`. -/
def torusSpinAPAP : QuadraticRefinement torusSymplecticForm :=
  ⟨fun u ↦ u.1 * u.2, by decide⟩

/-- Explicit enumeration `Fin 4 ≃ QuadraticRefinement torusSymplecticForm` ordering the four
torus spin structures as `(P/P, P/AP, AP/P, AP/AP)`. -/
def torusSpinEquiv : Fin 4 ≃ QuadraticRefinement torusSymplecticForm where
  toFun | 0 => torusSpinPP | 1 => torusSpinPAP | 2 => torusSpinAPP | 3 => torusSpinAPAP
  invFun q :=
    if q (1, 0) = 1 then if q (0, 1) = 1 then 0 else 1 else if q (0, 1) = 1 then 2 else 3
  left_inv i := by fin_cases i <;> rfl
  right_inv q := by
    have hxy : ∀ x y : ZMod 2, q (x, y) = x * q (1, 0) + y * q (0, 1) + x * y := by
      intro x y
      rw [show (x, y) = (x, 0) + (0, y) from Prod.ext (add_zero x).symm (zero_add y).symm,
        q.map_add, torusSymplecticForm_apply]
      have hx : q (x, 0) = x * q (1, 0) := by
        rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
          [rw [show (0, 0) = (0 : ZMod 2 × ZMod 2) from rfl, q.map_zero, zero_mul]; rw [one_mul]]
      have hy : q (0, y) = y * q (0, 1) := by
        rcases zmod2_eq_zero_or_one y with rfl | rfl <;>
          [rw [show (0, 0) = (0 : ZMod 2 × ZMod 2) from rfl, q.map_zero, zero_mul]; rw [one_mul]]
      rw [hx, hy]; simp
    rcases zmod2_eq_zero_or_one (q (1, 0)) with ha | ha <;>
      rcases zmod2_eq_zero_or_one (q (0, 1)) with hb | hb <;>
      · ext ⟨x, y⟩
        change (match if q (1, 0) = 1 then if q (0, 1) = 1 then (0 : Fin 4) else 1
          else if q (0, 1) = 1 then 2 else 3 with
          | 0 => torusSpinPP | 1 => torusSpinPAP | 2 => torusSpinAPP | 3 => torusSpinAPAP)
          (x, y) = q (x, y)
        rw [ha, hb, hxy x y, ha, hb]
        rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one y with rfl | rfl <;> decide

/-- The torus has `4` spin structures
(`Fintype.card (QuadraticRefinement torusSymplecticForm) = 4`). -/
theorem card_quadraticRefinement_torusSymplecticForm :
    Fintype.card (QuadraticRefinement torusSymplecticForm) = 4 := by
  rw [QuadraticRefinement.card_eq torusSymplecticForm_isAlt]; decide

/-- The `ZMod 2`-dimension of `(ZMod 2) × (ZMod 2)` equals `2 * 1`. -/
theorem finrank_torusHomology : Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) = 2 * 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; simp

private lemma sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ x : ZMod 2, f x = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]

private lemma arfGaussSum_torus_eval (q : QuadraticRefinement torusSymplecticForm) :
    arfGaussSum q = (-1 : ℤ) ^ (q (0, 0)).val + (-1 : ℤ) ^ (q (0, 1)).val +
      (-1 : ℤ) ^ (q (1, 0)).val + (-1 : ℤ) ^ (q (1, 1)).val := by
  rw [arfGaussSum_def, Fintype.sum_prod_type]; simp_rw [sum_zmod2]; ring

@[simp] theorem arfGaussSum_torusSpinPP : arfGaussSum torusSpinPP = -2 := by
  rw [arfGaussSum_torus_eval]; decide

@[simp] theorem arfGaussSum_torusSpinPAP : arfGaussSum torusSpinPAP = 2 := by
  rw [arfGaussSum_torus_eval]; decide

@[simp] theorem arfGaussSum_torusSpinAPP : arfGaussSum torusSpinAPP = 2 := by
  rw [arfGaussSum_torus_eval]; decide

@[simp] theorem arfGaussSum_torusSpinAPAP : arfGaussSum torusSpinAPAP = 2 := by
  rw [arfGaussSum_torus_eval]; decide

/-- Evaluation of the Arf invariants of the four torus spin structures `(P/P, P/AP, AP/P, AP/AP)`
as `(-1, 1, 1, 1)`. -/
theorem arfInvariant_torus_spinStructures (R : Type*) [CommRing R] [Invertible (2 : R)] :
    arfInvariant R 1 torusSpinPP = -1 ∧ arfInvariant R 1 torusSpinPAP = 1 ∧
    arfInvariant R 1 torusSpinAPP = 1 ∧ arfInvariant R 1 torusSpinAPAP = 1 := by
  simp only [arfInvariant_def, arfGaussSum_torusSpinPP, arfGaussSum_torusSpinPAP,
    arfGaussSum_torusSpinAPP, arfGaussSum_torusSpinAPAP, pow_one, Int.cast_neg, Int.cast_ofNat,
    mul_neg, invOf_mul_self]
  exact ⟨trivial, trivial, trivial, trivial⟩

private lemma toHomology_torus_pp (i : Fin 4) :
    toHomology torusSymplecticForm_nondegenerate torusSpinPP (torusSpinEquiv i) =
      ![(0, 0), (1, 0), (0, 1), (1, 1)] i := by
  apply toHomology_eq_of_forall_apply_eq
  exact (by decide : ∀ (k : Fin 4) (v : ZMod 2 × ZMod 2),
    torusSymplecticForm (![(0, 0), (1, 0), (0, 1), (1, 1)] k) v =
      torusSpinEquiv k v - torusSpinPP v) i

/-- Explicit `4 × 4` spin pairing matrix on the 2-torus with base spin structure `P/P`
(`torusSpinPP`), ordered by `(P/P, P/AP, AP/P, AP/AP)`. -/
theorem spinPairingMatrix_torus_eq (R : Type*) [CommRing R] :
    (spinPairingMatrix R torusSymplecticForm_nondegenerate torusSpinPP).reindex
        torusSpinEquiv.symm torusSpinEquiv.symm =
      Matrix.of ![![1, -1, -1, -1], ![1, -1, 1, 1], ![1, 1, -1, 1], ![1, 1, 1, -1]] := by
  ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    spinPairingMatrix_apply, toHomology_torus_pp, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    simp [torusSpinEquiv, torusSpinPP, torusSpinPAP, torusSpinAPP, torusSpinAPAP,
      ZMod.val_add, ZMod.val_one]

end TorusExample
end PaperLib.SpinStructure
end
