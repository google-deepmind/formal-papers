module

public import TauCeti.Algebra.CayleyDickson.Imaginary
public import TauCeti.Analysis.CayleyDickson.Quaternion

import Mathlib.Algebra.Order.Archimedean.Real.Hom
import TauCeti.Algebra.CayleyDickson.Artin

/-!
# Automorphisms of the Real Octonions and $G_2$-Transitivity

This module develops the seven-dimensional imaginary geometry of the real octonions
$\mathbb{O} = \mathrm{CayleyDickson}\,\mathbb{H}$ (`TauCeti.DivisionOctonionReal`), constructs
its real algebra automorphism group $G_2 = \mathrm{Aut}_{\mathbb{R}}(\mathbb{O})$
(`TauCeti.DivisionOctonionReal.AlgAut`), and proves $G_2$-transitivity on Cayley triples,
isometric pairs of imaginary octonions, and spheres in $\mathrm{Im}\,\mathbb{O}$ via explicit
Cayley--Dickson doubling automorphisms.

1. **Imaginary cross product, associator, and quaternionic subspaces**:
   Restriction of `TauCeti.CayleyDickson.cross` and `associator` to
   `TauCeti.CayleyDickson.imaginary` (`imaginaryCross`, `associator_mem_imaginary`,
   `associatorImag`), identification of the Euclidean inner product on `imaginary ℝ` with
   `imaginaryForm` (`inner_imaginary_eq_imaginaryForm`, `inner_eq_imaginaryForm`), and the
   imaginary quaternionic subspace `quatSubalgebraImag a b = span ℝ {a, b, a × b}`.
2. **Orthogonal imaginary and Cayley--Dickson doubling identities**:
   For imaginary `u`, `v`, and `x` with `u ⟂ v` and `x ⟂ {u, v, u × v}`, we prove
   `(u * v) * x = -(u * (v * x))` and `associator u v x = (2 : ℝ) • ((u * v) * x)`
   without coordinates, and derive the full Cayley--Dickson doubling multiplication rules between
   `span ℝ {1, u, v, u * v}` and `x`.
3. **The automorphism group `DivisionOctonionReal.AlgAut`**:
   Unital multiplicative `ℝ`-linear equivalences of `DivisionOctonionReal` form a group with
   `EquivLike`, `LinearEquivClass`, and `MulEquivClass` instances. Every automorphism automatically
   preserves `trace`, `star`, `normSq`, `‖·‖`, `⟪·, ·⟫_ℝ`, `imaginary ℝ`, `cross`,
   `associativeForm`, `associator`, `imaginaryCross`, and `quatSubalgebraImag`, restricts to an
   isometry of `imaginary ℝ` (`restrictImag`), and every `RingEquiv` of `DivisionOctonionReal`
   upgrades to an `AlgAut` (`AlgAut.ofRingEquiv`).
4. **Cayley--Dickson doubling automorphisms and $G_2$-transitivity**:
   Any Cayley triple `(u, v, ℓ)` of unit imaginary octonions with `u ⟂ v` and
   `ℓ ∈ (quatSubalgebraImag u v)ᗮ` determines an explicit automorphism `cayleyDoublingAut`
   sending the standard generators `(i, j, k, ℓ₀)` to `(u, v, u * v, ℓ)`, yielding transitivity
   on Cayley triples (`AlgAut.exists_map_cayleyTriple`), arbitrary norm- and angle-matching
   imaginary pairs (`AlgAut.exists_map_pair_eq`), spheres in `imaginary ℝ`
   (`AlgAut.exists_map_eq_of_norm_eq`), and a concrete nontrivial automorphism
   (`exists_algAut_ne_one`).

## Main declarations

- `TauCeti.CayleyDickson.imaginaryCross`, `TauCeti.CayleyDickson.associator_mem_imaginary`,
  `TauCeti.CayleyDickson.associatorImag`, `TauCeti.CayleyDickson.quatSubalgebraImag`,
  `TauCeti.CayleyDickson.inner_imaginary_eq_imaginaryForm`,
  `TauCeti.CayleyDickson.inner_eq_imaginaryForm`
- `TauCeti.CayleyDickson.mul_mul_eq_neg_mul_mul_of_orthogonal`,
  `TauCeti.CayleyDickson.associator_eq_two_smul_of_orthogonal`,
  `TauCeti.CayleyDickson.cayley_doubling_mul`
- `TauCeti.DivisionOctonionReal.AlgAut`, `TauCeti.DivisionOctonionReal.AlgAut.ofRingEquiv`,
  `TauCeti.DivisionOctonionReal.AlgAut.toLinearIsometryEquiv`,
  `TauCeti.DivisionOctonionReal.AlgAut.restrictImag`
- `TauCeti.DivisionOctonionReal.cayleyDoublingAut`,
  `TauCeti.DivisionOctonionReal.AlgAut.exists_map_cayleyTriple`,
  `TauCeti.DivisionOctonionReal.AlgAut.exists_map_pair_eq`,
  `TauCeti.DivisionOctonionReal.AlgAut.exists_map_eq_of_norm_eq`,
  `TauCeti.DivisionOctonionReal.exists_algAut_ne_one`

## References

* Michael Bickford, *$\varrho$: The Self-Referential Fixed Point of the Complex Exponential*,
  arXiv:2606.01668 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Module

open scoped Quaternion InnerProductSpace

namespace TauCeti

namespace CayleyDickson

/-! ### 1. Imaginary space, 7D cross product, and associator helpers -/

section ImaginaryHelpers

variable {R : Type*} [CommRing R]

/-- The associator of any three elements of `CayleyDickson ℍ[R]` lies in `imaginary R`. -/
theorem associator_mem_imaginary (a b c : CayleyDickson ℍ[R]) :
    associator a b c ∈ imaginary R := by
  rw [mem_imaginary, trace_apply, associator_apply, sub_fst, Quaternion.re_sub, re_mul_mul,
    sub_self, mul_zero]

/-- The associator restricted to `imaginary R`. -/
def associatorImag (a b c : imaginary R) : imaginary R :=
  ⟨associator a.val b.val c.val, associator_mem_imaginary a.val b.val c.val⟩

/-- Definitional unfolding of `TauCeti.CayleyDickson.associatorImag`. -/
theorem associatorImag_def (a b c : imaginary R) :
    associatorImag a b c =
      ⟨associator a.val b.val c.val, associator_mem_imaginary a.val b.val c.val⟩ :=
  rfl

@[simp] theorem coe_associatorImag (a b c : imaginary R) :
    (associatorImag a b c : CayleyDickson ℍ[R]) = associator a.val b.val c.val := rfl

@[simp] theorem associatorImag_self_left (a b : imaginary R) : associatorImag a a b = 0 :=
  Subtype.ext (associator_self_left a.val b.val)

@[simp] theorem associatorImag_self_right (a b : imaginary R) : associatorImag a b b = 0 :=
  Subtype.ext (associator_self_right a.val b.val)

@[simp] theorem associatorImag_self_outer (a b : imaginary R) : associatorImag a b a = 0 :=
  Subtype.ext (associator_self_outer a.val b.val)

/-- Swapping the first two arguments of `associatorImag` negates it. -/
theorem associatorImag_swap_left (a b c : imaginary R) :
    associatorImag b a c = -associatorImag a b c :=
  Subtype.ext (associator_swap_left a.val b.val c.val)

/-- Swapping the last two arguments of `associatorImag` negates it. -/
theorem associatorImag_swap_right (a b c : imaginary R) :
    associatorImag a c b = -associatorImag a b c :=
  Subtype.ext (associator_swap_right a.val b.val c.val)

/-- Swapping the outer two arguments of `associatorImag` negates it. -/
theorem associatorImag_swap_outer (a b c : imaginary R) :
    associatorImag c b a = -associatorImag a b c := by
  rw [associatorImag_swap_left, associatorImag_swap_right, associatorImag_swap_left, neg_neg]

section Cross

variable [Invertible (2 : R)]

/-- The seven-dimensional cross product on `imaginary R`. -/
def imaginaryCross (a b : imaginary R) : imaginary R :=
  ⟨cross a.val b.val, cross_mem_imaginary a.val b.val⟩

/-- Definitional unfolding of `TauCeti.CayleyDickson.imaginaryCross`. -/
theorem imaginaryCross_def (a b : imaginary R) :
    imaginaryCross a b = ⟨cross a.val b.val, cross_mem_imaginary a.val b.val⟩ := rfl

@[simp] theorem coe_imaginaryCross (a b : imaginary R) :
    (imaginaryCross a b : CayleyDickson ℍ[R]) = cross a.val b.val := rfl

/-- Antisymmetry of the imaginary cross product: `b × a = -(a × b)`. -/
theorem imaginaryCross_swap (a b : imaginary R) :
    imaginaryCross b a = -imaginaryCross a b :=
  Subtype.ext (cross_swap a.val b.val)

@[simp] theorem imaginaryCross_self (a : imaginary R) : imaginaryCross a a = 0 :=
  Subtype.ext (cross_self a.val)

@[simp] theorem imaginaryCross_zero_left (b : imaginary R) : imaginaryCross 0 b = 0 :=
  Subtype.ext (by rw [coe_imaginaryCross, Submodule.coe_zero, map_zero, LinearMap.zero_apply])

@[simp] theorem imaginaryCross_zero_right (a : imaginary R) : imaginaryCross a 0 = 0 :=
  Subtype.ext (by rw [coe_imaginaryCross, Submodule.coe_zero, map_zero])

@[simp]
theorem imaginaryCross_neg_left (a b : imaginary R) :
    imaginaryCross (-a) b = -imaginaryCross a b :=
  Subtype.ext (by
    rw [coe_imaginaryCross, Submodule.coe_neg, map_neg, LinearMap.neg_apply,
      Submodule.coe_neg, coe_imaginaryCross])

@[simp]
theorem imaginaryCross_neg_right (a b : imaginary R) :
    imaginaryCross a (-b) = -imaginaryCross a b :=
  Subtype.ext (by
    rw [coe_imaginaryCross, Submodule.coe_neg, map_neg, Submodule.coe_neg, coe_imaginaryCross])

theorem imaginaryCross_add_left (a₁ a₂ b : imaginary R) :
    imaginaryCross (a₁ + a₂) b = imaginaryCross a₁ b + imaginaryCross a₂ b :=
  Subtype.ext (by
    rw [coe_imaginaryCross, Submodule.coe_add, map_add, LinearMap.add_apply, Submodule.coe_add,
      coe_imaginaryCross, coe_imaginaryCross])

theorem imaginaryCross_add_right (a b₁ b₂ : imaginary R) :
    imaginaryCross a (b₁ + b₂) = imaginaryCross a b₁ + imaginaryCross a b₂ :=
  Subtype.ext (by
    rw [coe_imaginaryCross, Submodule.coe_add, map_add, Submodule.coe_add, coe_imaginaryCross,
      coe_imaginaryCross])

theorem imaginaryCross_smul_left (r : R) (a b : imaginary R) :
    imaginaryCross (r • a) b = r • imaginaryCross a b :=
  Subtype.ext (by
    rw [coe_imaginaryCross, SetLike.val_smul, map_smul, LinearMap.smul_apply, SetLike.val_smul,
      coe_imaginaryCross])

theorem imaginaryCross_smul_right (r : R) (a b : imaginary R) :
    imaginaryCross a (r • b) = r • imaginaryCross a b :=
  Subtype.ext (by
    rw [coe_imaginaryCross, SetLike.val_smul, map_smul, SetLike.val_smul, coe_imaginaryCross])

end Cross

end ImaginaryHelpers

section RealImaginary

/-- The inner product against an imaginary octonion coincides with `imaginaryForm`. -/
theorem inner_eq_imaginaryForm_of_mem {x y : DivisionOctonionReal} (hy : y ∈ imaginary ℝ) :
    ⟪x, y⟫_ℝ = imaginaryForm x y := by
  rw [real_inner_eq_re_mul_star, imaginaryForm_eq_re_mul_star x hy]

/-- On `imaginary ℝ`, the ambient real inner product `⟪a.1, b.1⟫_ℝ` equals
`imaginaryForm a.1 b.1`. -/
theorem inner_imaginary_eq_imaginaryForm (a b : imaginary ℝ) :
    ⟪a.val, b.val⟫_ℝ = imaginaryForm a.val b.val :=
  inner_eq_imaginaryForm_of_mem b.property

/-- On `imaginary ℝ`, the inner product `⟪a, b⟫_ℝ` equals `imaginaryForm a.1 b.1`. -/
theorem inner_eq_imaginaryForm (a b : imaginary ℝ) :
    ⟪a, b⟫_ℝ = imaginaryForm a.val b.val := by
  rw [Submodule.coe_inner, inner_imaginary_eq_imaginaryForm]

/-- An imaginary octonion is orthogonal to `1`. -/
@[simp]
theorem inner_one_of_mem_imaginary {x : DivisionOctonionReal} (hx : x ∈ imaginary ℝ) :
    ⟪x, (1 : DivisionOctonionReal)⟫_ℝ = 0 := by
  rw [real_inner_eq_re_mul_star, star_one, mul_one, mem_imaginary_iff_re.mp hx]

/-- `1` is orthogonal to every imaginary octonion. -/
@[simp]
theorem one_inner_of_mem_imaginary {x : DivisionOctonionReal} (hx : x ∈ imaginary ℝ) :
    ⟪(1 : DivisionOctonionReal), x⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_one_of_mem_imaginary hx]

/-- The square of an imaginary real octonion is `-‖x‖ ^ 2 • 1`. -/
theorem mul_self_of_mem_imaginary {x : DivisionOctonionReal} (hx : x ∈ imaginary ℝ) :
    x * x = -(‖x‖ ^ 2) • (1 : DivisionOctonionReal) := by
  rw [mul_self, mem_imaginary.mp hx, zero_smul, zero_sub, norm_sq_eq_normSq, neg_smul]

/-- Product of two imaginary real octonions in terms of the real inner product and `cross`. -/
theorem mul_eq_neg_inner_smul_one_add_cross {x y : DivisionOctonionReal} (hx : x ∈ imaginary ℝ)
    (hy : y ∈ imaginary ℝ) :
    x * y = -⟪x, y⟫_ℝ • (1 : DivisionOctonionReal) + cross x y := by
  rw [inner_eq_imaginaryForm_of_mem hy, mul_eq_neg_smul_one_add_cross hx hy]

/-- Orthogonal imaginary real octonions have purely imaginary product equal to `cross x y`. -/
theorem mul_eq_cross_of_inner_eq_zero {x y : DivisionOctonionReal} (hx : x ∈ imaginary ℝ)
    (hy : y ∈ imaginary ℝ) (hxy : ⟪x, y⟫_ℝ = 0) :
    x * y = cross x y := by
  rw [mul_eq_neg_inner_smul_one_add_cross hx hy, hxy, neg_zero, zero_smul, zero_add]

/-- Orthogonal imaginary real octonions anticommute: `x * y = -(y * x)`. -/
theorem mul_eq_neg_mul_swap_of_inner_eq_zero {x y : DivisionOctonionReal} (hx : x ∈ imaginary ℝ)
    (hy : y ∈ imaginary ℝ) (hxy : ⟪x, y⟫_ℝ = 0) :
    x * y = -(y * x) := by
  have h := mul_add_mul_swap_of_mem hx hy
  rw [← inner_eq_imaginaryForm_of_mem hy, hxy, mul_zero, neg_zero, zero_smul] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The cross product `x × y` is orthogonal to `x` in `DivisionOctonionReal`. -/
@[simp]
theorem inner_cross_self_left (x y : DivisionOctonionReal) : ⟪cross x y, x⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_eq_imaginaryForm_of_mem (cross_mem_imaginary x y),
    imaginaryForm_comm, imaginaryForm_cross_self_left]

/-- The cross product `x × y` is orthogonal to `y` in `DivisionOctonionReal`. -/
@[simp]
theorem inner_cross_self_right (x y : DivisionOctonionReal) : ⟪cross x y, y⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_eq_imaginaryForm_of_mem (cross_mem_imaginary x y),
    imaginaryForm_comm, imaginaryForm_cross_self_right]

/-- `x` is orthogonal to the cross product `x × y` in `DivisionOctonionReal`. -/
@[simp]
theorem inner_self_cross_left (x y : DivisionOctonionReal) : ⟪x, cross x y⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_cross_self_left]

/-- `y` is orthogonal to the cross product `x × y` in `DivisionOctonionReal`. -/
@[simp]
theorem inner_self_cross_right (x y : DivisionOctonionReal) : ⟪y, cross x y⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_cross_self_right]

/-- In `imaginary ℝ`, `imaginaryCross a b` is orthogonal to `a`. -/
theorem inner_imaginaryCross_self_left (a b : imaginary ℝ) : ⟪imaginaryCross a b, a⟫_ℝ = 0 := by
  rw [Submodule.coe_inner, coe_imaginaryCross, inner_cross_self_left]

/-- In `imaginary ℝ`, `imaginaryCross a b` is orthogonal to `b`. -/
theorem inner_imaginaryCross_self_right (a b : imaginary ℝ) : ⟪imaginaryCross a b, b⟫_ℝ = 0 := by
  rw [Submodule.coe_inner, coe_imaginaryCross, inner_cross_self_right]

/-- In `imaginary ℝ`, `a` is orthogonal to `imaginaryCross a b`. -/
theorem inner_self_imaginaryCross_left (a b : imaginary ℝ) : ⟪a, imaginaryCross a b⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_imaginaryCross_self_left]

/-- In `imaginary ℝ`, `b` is orthogonal to `imaginaryCross a b`. -/
theorem inner_self_imaginaryCross_right (a b : imaginary ℝ) : ⟪b, imaginaryCross a b⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_imaginaryCross_self_right]

/-- Squared-norm identity for `imaginaryCross`:
`‖a × b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫_ℝ ^ 2`. -/
theorem norm_imaginaryCross_sq (a b : imaginary ℝ) :
    ‖imaginaryCross a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫_ℝ ^ 2 := by
  rw [← Submodule.norm_coe (imaginaryCross a b), ← Submodule.norm_coe a, ← Submodule.norm_coe b,
    coe_imaginaryCross, norm_sq_eq_normSq, normSq_cross a.property b.property,
      imaginaryForm_self_of_mem a.property,
    imaginaryForm_self_of_mem b.property, ← norm_sq_eq_normSq a.val, ← norm_sq_eq_normSq b.val,
    ← inner_imaginary_eq_imaginaryForm a b, Submodule.coe_inner]

/-- Double cross product formula on `imaginary ℝ`:
`a × (a × b) = ⟪a, b⟫_ℝ • a - ‖a‖ ^ 2 • b`. -/
theorem imaginaryCross_imaginaryCross_eq_smul_sub_smul (a b : imaginary ℝ) :
    imaginaryCross a (imaginaryCross a b) = ⟪a, b⟫_ℝ • a - ‖a‖ ^ 2 • b := by
  rw [Subtype.ext_iff, coe_imaginaryCross, coe_imaginaryCross, Submodule.coe_sub,
    SetLike.val_smul, SetLike.val_smul, cross_cross_eq_smul_sub_smul a.property b.property,
    ← inner_eq_imaginaryForm a b, imaginaryForm_self_of_mem a.property, ← norm_sq_eq_normSq,
    Submodule.norm_coe]

/-- Associator identity on `imaginary ℝ`:
`(a × b) × c - a × (b × c) = associatorImag a b c + ⟪a, b⟫_ℝ • c - ⟪b, c⟫_ℝ • a`. -/
theorem imaginaryCross_imaginaryCross_sub (a b c : imaginary ℝ) :
    imaginaryCross (imaginaryCross a b) c - imaginaryCross a (imaginaryCross b c) =
      associatorImag a b c + ⟪a, b⟫_ℝ • c - ⟪b, c⟫_ℝ • a := by
  rw [Subtype.ext_iff, Submodule.coe_sub, Submodule.coe_sub, Submodule.coe_add,
    coe_imaginaryCross, coe_imaginaryCross, coe_imaginaryCross, coe_imaginaryCross,
    coe_associatorImag, SetLike.val_smul, SetLike.val_smul,
    cross_cross_sub_cross_cross a.property b.property c.property, ← inner_eq_imaginaryForm a b,
    ← inner_eq_imaginaryForm b c]

/-- Cyclic symmetry of the scalar triple product `⟪imaginaryCross a b, c⟫_ℝ`. -/
theorem inner_imaginaryCross_rotate (a b c : imaginary ℝ) :
    ⟪imaginaryCross b c, a⟫_ℝ = ⟪imaginaryCross a b, c⟫_ℝ := by
  rw [inner_eq_imaginaryForm, inner_eq_imaginaryForm, coe_imaginaryCross, coe_imaginaryCross,
    ← associativeForm_apply, ← associativeForm_apply, associativeForm_rotate]

/-- The imaginary part of the quaternionic subalgebra generated by `a, b : imaginary ℝ`. -/
noncomputable def quatSubalgebraImag (a b : imaginary ℝ) : Submodule ℝ (imaginary ℝ) :=
  Submodule.span ℝ {a, b, imaginaryCross a b}

/-- Definitional unfolding of `TauCeti.CayleyDickson.quatSubalgebraImag`. -/
theorem quatSubalgebraImag_def (a b : imaginary ℝ) :
    quatSubalgebraImag a b = Submodule.span ℝ {a, b, imaginaryCross a b} :=
  rfl

/-- The first generator `a` lies in `quatSubalgebraImag a b`. -/
theorem left_mem_quatSubalgebraImag (a b : imaginary ℝ) : a ∈ quatSubalgebraImag a b :=
  Submodule.subset_span (by simp)

/-- The second generator `b` lies in `quatSubalgebraImag a b`. -/
theorem right_mem_quatSubalgebraImag (a b : imaginary ℝ) : b ∈ quatSubalgebraImag a b :=
  Submodule.subset_span (by simp)

/-- The cross product `imaginaryCross a b` lies in `quatSubalgebraImag a b`. -/
theorem imaginaryCross_mem_quatSubalgebraImag (a b : imaginary ℝ) :
    imaginaryCross a b ∈ quatSubalgebraImag a b :=
  Submodule.subset_span (by simp)

/-- Membership in `(quatSubalgebraImag a b)ᗮ` is orthogonality to `a`, `b`, and `a × b`. -/
theorem mem_orthogonal_quatSubalgebraImag_iff (a b x : imaginary ℝ) :
    x ∈ (quatSubalgebraImag a b)ᗮ ↔
      ⟪x, a⟫_ℝ = 0 ∧ ⟪x, b⟫_ℝ = 0 ∧ ⟪x, imaginaryCross a b⟫_ℝ = 0 := by
  rw [quatSubalgebraImag_def, Submodule.mem_orthogonal']
  refine ⟨fun h ↦ ⟨h a (Submodule.subset_span (by simp)), h b (Submodule.subset_span (by simp)),
      h (imaginaryCross a b) (Submodule.subset_span (by simp))⟩, fun ⟨ha, hb, hab⟩ y hy ↦ ?_⟩
  rw [Submodule.mem_span_insert] at hy
  rcases hy with ⟨c₁, z, hz, rfl⟩
  rw [Submodule.mem_span_insert] at hz
  rcases hz with ⟨c₂, w, hw, rfl⟩
  rw [Submodule.mem_span_singleton] at hw
  rcases hw with ⟨c₃, rfl⟩
  simp only [inner_add_right, inner_smul_right, ha, hb, hab, mul_zero, add_zero]

/-- `quatSubalgebraImag a b` has real dimension at most `3`. -/
theorem finrank_quatSubalgebraImag_le (a b : imaginary ℝ) :
    finrank ℝ (quatSubalgebraImag a b) ≤ 3 := by
  classical
  rw [quatSubalgebraImag_def]
  exact (finrank_span_le_card ({a, b, imaginaryCross a b} : Set (imaginary ℝ))).trans
    (by simpa using Finset.card_le_three)

end RealImaginary

/-! ### 2. Orthogonal imaginary and Cayley--Dickson doubling identities -/

section DoublingIdentities

private theorem inner_mul_left_adj (u a b : DivisionOctonionReal) :
    ⟪u * a, b⟫_ℝ = ⟪a, star u * b⟫_ℝ := by
  rw [real_inner_eq_re_mul_star, real_inner_eq_re_mul_star, star_mul, star_star, re_mul_mul,
    re_mul_comm u (a * star b), re_mul_mul]

private theorem inner_mul_self_left_eq_zero {a b : DivisionOctonionReal} (hb : b ∈ imaginary ℝ) :
    ⟪a * b, a⟫_ℝ = 0 := by
  calc
    ⟪a * b, a⟫_ℝ = ⟪a * b, a * 1⟫_ℝ := by rw [mul_one]
    _ = ‖a‖ ^ 2 * ⟪b, 1⟫_ℝ := inner_mul_mul_left a b 1
    _ = 0 := by rw [inner_one_of_mem_imaginary hb, mul_zero]

/-- For orthogonal imaginary octonions `u, v, x` with `x ⟂ u × v`, the product `(u * v) * x`
equals `-(u * (v * x))`. -/
theorem mul_mul_eq_neg_mul_mul_of_orthogonal {u v x : DivisionOctonionReal}
    (hu : u ∈ imaginary ℝ) (hv : v ∈ imaginary ℝ) (hx : x ∈ imaginary ℝ)
    (huv : ⟪u, v⟫_ℝ = 0) (hxu : ⟪x, u⟫_ℝ = 0) (hxv : ⟪x, v⟫_ℝ = 0)
    (hxuv : ⟪x, cross u v⟫_ℝ = 0) :
    (u * v) * x = -(u * (v * x)) := by
  by_cases hu0 : u = 0
  · simp [hu0]
  have hux_mem : u * x ∈ imaginary ℝ := by
    rw [mul_eq_cross_of_inner_eq_zero hu hx (by rwa [real_inner_comm])]
    exact cross_mem_imaginary u x
  have hvx_mem : v * x ∈ imaginary ℝ := by
    rw [mul_eq_cross_of_inner_eq_zero hv hx (by rwa [real_inner_comm])]
    exact cross_mem_imaginary v x
  have huvx_mem : u * (v * x) ∈ imaginary ℝ := by
    rw [mem_imaginary_iff_re]
    have hre : (u * (v * x)).fst.re = -⟪u, v * x⟫_ℝ := by
      rw [real_inner_eq_re_mul_star, mem_imaginary_iff_star_eq_neg.mp hvx_mem, mul_neg, neg_fst,
        Quaternion.re_neg, neg_neg]
    have hperp : ⟪u, v * x⟫_ℝ = 0 := by
      rw [mul_eq_cross_of_inner_eq_zero hv hx (by rwa [real_inner_comm]),
        inner_eq_imaginaryForm_of_mem (cross_mem_imaginary v x), imaginaryForm_comm,
        ← associativeForm_apply, associativeForm_rotate, associativeForm_apply,
        ← inner_eq_imaginaryForm_of_mem hx, real_inner_comm]
      exact hxuv
    rw [hre, hperp, neg_zero]
  have h_ux_u : (u * x) * u = ‖u‖ ^ 2 • x := by
    have horth : ⟪u * x, u⟫_ℝ = 0 := inner_mul_self_left_eq_zero hx
    rw [mul_eq_neg_mul_swap_of_inner_eq_zero hux_mem hu horth, ← left_alternative,
      mul_self_of_mem_imaginary hu, neg_smul, neg_mul, smul_mul_assoc, one_mul, neg_neg]
  have h_uvx_u : (u * (v * x)) * u = ‖u‖ ^ 2 • (v * x) := by
    have horth : ⟪u * (v * x), u⟫_ℝ = 0 := inner_mul_self_left_eq_zero hvx_mem
    rw [mul_eq_neg_mul_swap_of_inner_eq_zero huvx_mem hu horth, ← left_alternative,
      mul_self_of_mem_imaginary hu, neg_smul, neg_mul, smul_mul_assoc, one_mul, neg_neg]
  have h_lhs : ((u * v) * x) * u = -(‖u‖ ^ 2 • (v * x)) := by
    calc
      ((u * v) * x) * u = -(((v * u) * x) * u) := by
        rw [mul_eq_neg_mul_swap_of_inner_eq_zero hu hv huv, neg_mul, neg_mul]
      _ = -(v * ((u * x) * u)) := by rw [← moufang_right v x u]
      _ = -(‖u‖ ^ 2 • (v * x)) := by rw [h_ux_u, mul_smul_comm]
  have hmul : ((u * v) * x + u * (v * x)) * u = 0 := by
    rw [add_mul, h_lhs, h_uvx_u, neg_add_cancel]
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hmul).resolve_right hu0)

/-- For orthogonal imaginary octonions `u, v, x` with `x ⟂ u × v`, the associator satisfies
`associator u v x = (2 : ℝ) • ((u * v) * x)`. -/
theorem associator_eq_two_smul_of_orthogonal {u v x : DivisionOctonionReal}
    (hu : u ∈ imaginary ℝ) (hv : v ∈ imaginary ℝ) (hx : x ∈ imaginary ℝ)
    (huv : ⟪u, v⟫_ℝ = 0) (hxu : ⟪x, u⟫_ℝ = 0) (hxv : ⟪x, v⟫_ℝ = 0)
    (hxuv : ⟪x, cross u v⟫_ℝ = 0) :
    associator u v x = (2 : ℝ) • ((u * v) * x) := by
  rw [associator_apply, mul_mul_eq_neg_mul_mul_of_orthogonal hu hv hx huv hxu hxv hxuv]
  module

private theorem mem_quatSpan_star {u v a : DivisionOctonionReal}
    (ha : a ∈ Submodule.span ℝ ({1, u, v, u * v} : Set DivisionOctonionReal)) :
    star a ∈ Submodule.span ℝ ({1, u, v, u * v} : Set DivisionOctonionReal) :=
  star_mem_of_one_mem (Submodule.subset_span (by simp)) ha

private theorem mem_quatSpan_mul {u v a b : DivisionOctonionReal}
    (ha : a ∈ Submodule.span ℝ ({1, u, v, u * v} : Set DivisionOctonionReal))
    (hb : b ∈ Submodule.span ℝ ({1, u, v, u * v} : Set DivisionOctonionReal)) :
    a * b ∈ Submodule.span ℝ ({1, u, v, u * v} : Set DivisionOctonionReal) := by
  rw [← adjoin_toSubmodule_eq_span, NonUnitalSubalgebra.mem_toSubmodule] at ha hb ⊢
  exact mul_mem ha hb

/-- Cayley--Dickson conjugation exchange rule: for `a ∈ span ℝ {1, u, v, u * v}` and `x`
orthogonal to `{u, v, u × v}` in `imaginary ℝ`, `a * x = x * star a`. -/
theorem mul_eq_mul_star_of_mem_span_quat {u v x a : DivisionOctonionReal}
    (hu : u ∈ imaginary ℝ) (hv : v ∈ imaginary ℝ) (hx : x ∈ imaginary ℝ)
    (huv : ⟪u, v⟫_ℝ = 0) (hxu : ⟪x, u⟫_ℝ = 0) (hxv : ⟪x, v⟫_ℝ = 0)
    (hxuv : ⟪x, cross u v⟫_ℝ = 0)
    (ha : a ∈ Submodule.span ℝ ({1, u, v, u * v} : Set DivisionOctonionReal)) :
    a * x = x * star a := by
  induction ha using Submodule.span_induction with
  | mem y hy =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with hy | hy | hy | hy <;> rw [hy]
    · simp
    · rw [mem_imaginary_iff_star_eq_neg.mp hu, mul_neg,
        mul_eq_neg_mul_swap_of_inner_eq_zero hu hx (by rwa [real_inner_comm])]
    · rw [mem_imaginary_iff_star_eq_neg.mp hv, mul_neg,
        mul_eq_neg_mul_swap_of_inner_eq_zero hv hx (by rwa [real_inner_comm])]
    · have huv_mem : u * v ∈ imaginary ℝ := by
        rw [mul_eq_cross_of_inner_eq_zero hu hv huv]
        exact cross_mem_imaginary u v
      have hxuv' : ⟪u * v, x⟫_ℝ = 0 := by
        rw [mul_eq_cross_of_inner_eq_zero hu hv huv, real_inner_comm]
        exact hxuv
      rw [mem_imaginary_iff_star_eq_neg.mp huv_mem, mul_neg,
        mul_eq_neg_mul_swap_of_inner_eq_zero huv_mem hx hxuv']
  | zero => simp
  | add y z _ _ hy hz => rw [add_mul, star_add, mul_add, hy, hz]
  | smul r y _ hy => rw [smul_mul_assoc, star_smul, mul_smul_comm, hy]

/-- Cayley--Dickson left action rule: for `a, b ∈ span ℝ {1, u, v, u * v}` and `x` orthogonal
to `{u, v, u × v}` in `imaginary ℝ`, `a * (b * x) = (b * a) * x`. -/
theorem mul_mul_eq_mul_swap_mul_of_mem_span_quat {u v x a b : DivisionOctonionReal}
    (hu : u ∈ imaginary ℝ) (hv : v ∈ imaginary ℝ) (hx : x ∈ imaginary ℝ)
    (huv : ⟪u, v⟫_ℝ = 0) (hxu : ⟪x, u⟫_ℝ = 0) (hxv : ⟪x, v⟫_ℝ = 0)
    (hxuv : ⟪x, cross u v⟫_ℝ = 0)
    (ha : a ∈ Submodule.span ℝ ({1, u, v, u * v} : Set DivisionOctonionReal))
    (hb : b ∈ Submodule.span ℝ ({1, u, v, u * v} : Set DivisionOctonionReal)) :
    a * (b * x) = (b * a) * x := by
  have huv_mem : u * v ∈ imaginary ℝ := by
    rw [mul_eq_cross_of_inner_eq_zero hu hv huv]
    exact cross_mem_imaginary u v
  have hxuv' : ⟪x, u * v⟫_ℝ = 0 := by
    rw [mul_eq_cross_of_inner_eq_zero hu hv huv]
    exact hxuv
  have h_u_uv : u * (u * v) = -(‖u‖ ^ 2 • v) := by
    rw [← left_alternative, mul_self_of_mem_imaginary hu, neg_smul, neg_mul, smul_mul_assoc,
      one_mul]
  have h_uv_u : (u * v) * u = ‖u‖ ^ 2 • v := by
    rw [mul_eq_neg_mul_swap_of_inner_eq_zero hu hv huv, neg_mul, right_alternative,
      mul_self_of_mem_imaginary hu, neg_smul, mul_neg, mul_smul_comm, mul_one, neg_neg]
  have h_uv_v : (u * v) * v = -(‖v‖ ^ 2 • u) := by
    rw [right_alternative, mul_self_of_mem_imaginary hv, neg_smul, mul_neg, mul_smul_comm, mul_one]
  have h_v_uv : v * (u * v) = ‖v‖ ^ 2 • u := by
    rw [mul_eq_neg_mul_swap_of_inner_eq_zero hu hv huv, mul_neg, ← left_alternative,
      mul_self_of_mem_imaginary hv, neg_smul, neg_mul, smul_mul_assoc, one_mul, neg_neg]
  induction ha using Submodule.span_induction generalizing b with
  | mem y hy =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with hy | hy | hy | hy <;> rw [hy]
    · simp only [one_mul, mul_one]
    · induction hb using Submodule.span_induction with
      | mem z hz =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with hz | hz | hz | hz <;> rw [hz]
        · simp only [one_mul]
        · rw [left_alternative]
        · rw [mul_eq_neg_mul_swap_of_inner_eq_zero hv hu (by rwa [real_inner_comm]),
            neg_mul, mul_mul_eq_neg_mul_mul_of_orthogonal hu hv hx huv hxu hxv hxuv, neg_neg]
        · rw [h_uv_u, smul_mul_assoc,
            mul_mul_eq_neg_mul_mul_of_orthogonal hu hv hx huv hxu hxv hxuv, mul_neg,
            ← left_alternative, mul_self_of_mem_imaginary hu, neg_smul, neg_mul, neg_neg,
            smul_mul_assoc, one_mul]
      | zero => simp only [zero_mul, mul_zero]
      | add z₁ z₂ _ _ hz₁ hz₂ => rw [add_mul, mul_add, add_mul, add_mul, hz₁, hz₂]
      | smul r z _ hz => rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, hz]
    · induction hb using Submodule.span_induction with
      | mem z hz =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with hz | hz | hz | hz <;> rw [hz]
        · simp only [one_mul]
        · rw [mul_eq_neg_mul_swap_of_inner_eq_zero hu hv huv, neg_mul,
            mul_mul_eq_neg_mul_mul_of_orthogonal hv hu hx (by rwa [real_inner_comm]) hxv hxu
              (by rw [cross_swap, inner_neg_right, hxuv, neg_zero]),
            neg_neg]
        · rw [left_alternative]
        · rw [h_uv_v, neg_mul, smul_mul_assoc,
            mul_eq_neg_mul_swap_of_inner_eq_zero hu hv huv, neg_mul,
            mul_mul_eq_neg_mul_mul_of_orthogonal hv hu hx (by rwa [real_inner_comm]) hxv hxu
              (by rw [cross_swap, inner_neg_right, hxuv, neg_zero]),
            neg_neg, ← left_alternative, mul_self_of_mem_imaginary hv, neg_smul, neg_mul,
            smul_mul_assoc, one_mul]
      | zero => simp only [zero_mul, mul_zero]
      | add z₁ z₂ _ _ hz₁ hz₂ => rw [add_mul, mul_add, add_mul, add_mul, hz₁, hz₂]
      | smul r z _ hz => rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, hz]
    · induction hb using Submodule.span_induction with
      | mem z hz =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with hz | hz | hz | hz <;> rw [hz]
        · simp only [one_mul]
        · have hxuvu : ⟪x, cross (u * v) u⟫_ℝ = 0 := by
            rw [← mul_eq_cross_of_inner_eq_zero huv_mem hu
              (by rw [mul_eq_cross_of_inner_eq_zero hu hv huv, inner_cross_self_left]),
              h_uv_u, inner_smul_right, hxv, mul_zero]
          have h' := mul_mul_eq_neg_mul_mul_of_orthogonal huv_mem hu hx
            (by rw [mul_eq_cross_of_inner_eq_zero hu hv huv, inner_cross_self_left]) hxuv' hxu
            hxuvu
          rw [h_uv_u, smul_mul_assoc] at h'
          rw [h_u_uv, neg_mul, smul_mul_assoc, neg_eq_iff_eq_neg.mp h'.symm]
        · have hxuvv : ⟪x, cross (u * v) v⟫_ℝ = 0 := by
            rw [← mul_eq_cross_of_inner_eq_zero huv_mem hv
              (by rw [mul_eq_cross_of_inner_eq_zero hu hv huv, inner_cross_self_right]),
              h_uv_v, inner_neg_right, inner_smul_right, hxu, mul_zero, neg_zero]
          have h' := mul_mul_eq_neg_mul_mul_of_orthogonal huv_mem hv hx
            (by rw [mul_eq_cross_of_inner_eq_zero hu hv huv, inner_cross_self_right]) hxuv' hxv
            hxuvv
          rw [h_uv_v, neg_mul, smul_mul_assoc] at h'
          rw [h_v_uv, smul_mul_assoc, neg_inj.mp h'.symm]
        · rw [left_alternative]
      | zero => simp only [zero_mul, mul_zero]
      | add z₁ z₂ _ _ hz₁ hz₂ => rw [add_mul, mul_add, add_mul, add_mul, hz₁, hz₂]
      | smul r z _ hz => rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, hz]
  | zero => simp only [zero_mul, mul_zero]
  | add y₁ y₂ _ _ hy₁ hy₂ => rw [add_mul, mul_add, add_mul, hy₁ hb, hy₂ hb]
  | smul r y _ hy => rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, hy hb]

/-- Cayley--Dickson right action rule: for `a, b ∈ span ℝ {1, u, v, u * v}` and `x` orthogonal
to `{u, v, u × v}` in `imaginary ℝ`, `(a * x) * b = (a * star b) * x`. -/
theorem mul_mul_right_eq_mul_star_mul_of_mem_span_quat {u v x a b : DivisionOctonionReal}
    (hu : u ∈ imaginary ℝ) (hv : v ∈ imaginary ℝ) (hx : x ∈ imaginary ℝ)
    (huv : ⟪u, v⟫_ℝ = 0) (hxu : ⟪x, u⟫_ℝ = 0) (hxv : ⟪x, v⟫_ℝ = 0)
    (hxuv : ⟪x, cross u v⟫_ℝ = 0)
    (ha : a ∈ Submodule.span ℝ ({1, u, v, u * v} : Set DivisionOctonionReal))
    (hb : b ∈ Submodule.span ℝ ({1, u, v, u * v} : Set DivisionOctonionReal)) :
    (a * x) * b = (a * star b) * x := by
  have hstar_inner : star ((a * x) * b) = star ((a * star b) * x) := by
    rw [star_mul, star_mul, star_mul, mem_imaginary_iff_star_eq_neg.mp hx, neg_mul,
      ← mul_eq_mul_star_of_mem_span_quat hu hv hx huv hxu hxv hxuv ha,
      mul_neg, mul_mul_eq_mul_swap_mul_of_mem_span_quat hu hv hx huv hxu hxv hxuv
        (mem_quatSpan_star hb) ha,
      mul_eq_mul_star_of_mem_span_quat hu hv hx huv hxu hxv hxuv
        (mem_quatSpan_mul ha (mem_quatSpan_star hb)),
      neg_mul]
  exact star_injective hstar_inner

/-- Cayley--Dickson cross-multiplication rule: for `a, b ∈ span ℝ {1, u, v, u * v}` and `x`
orthogonal to `{u, v, u × v}` in `imaginary ℝ`,
`(a * x) * (b * x) = -(‖x‖ ^ 2 • (star b * a))`. -/
theorem mul_mul_mul_eq_neg_norm_sq_smul_of_mem_span_quat {u v x a b : DivisionOctonionReal}
    (hu : u ∈ imaginary ℝ) (hv : v ∈ imaginary ℝ) (hx : x ∈ imaginary ℝ)
    (huv : ⟪u, v⟫_ℝ = 0) (hxu : ⟪x, u⟫_ℝ = 0) (hxv : ⟪x, v⟫_ℝ = 0)
    (hxuv : ⟪x, cross u v⟫_ℝ = 0)
    (ha : a ∈ Submodule.span ℝ ({1, u, v, u * v} : Set DivisionOctonionReal))
    (hb : b ∈ Submodule.span ℝ ({1, u, v, u * v} : Set DivisionOctonionReal)) :
    (a * x) * (b * x) = -(‖x‖ ^ 2 • (star b * a)) := by
  have hba : star b * a ∈ Submodule.span ℝ ({1, u, v, u * v} : Set DivisionOctonionReal) :=
    mem_quatSpan_mul (mem_quatSpan_star hb) ha
  calc
    (a * x) * (b * x) = (x * star a) * (b * x) := by
      rw [mul_eq_mul_star_of_mem_span_quat hu hv hx huv hxu hxv hxuv ha]
    _ = (x * (star a * b)) * x := moufang_middle (star a) b x
    _ = (x * star (star b * a)) * x := by rw [star_mul, star_star]
    _ = ((star b * a) * x) * x := by
      rw [← mul_eq_mul_star_of_mem_span_quat hu hv hx huv hxu hxv hxuv hba]
    _ = (star b * a) * (x * x) := right_alternative (star b * a) x
    _ = -(‖x‖ ^ 2 • (star b * a)) := by
      rw [mul_self_of_mem_imaginary hx, neg_smul, mul_neg, mul_smul_comm, mul_one]

/-- Full **Cayley--Dickson doubling multiplication formula** for
`a, b, c, d ∈ span ℝ {1, u, v, u * v}` and `x` orthogonal to `{u, v, u × v}` in `imaginary ℝ`. -/
theorem cayley_doubling_mul {u v x a b c d : DivisionOctonionReal}
    (hu : u ∈ imaginary ℝ) (hv : v ∈ imaginary ℝ) (hx : x ∈ imaginary ℝ)
    (huv : ⟪u, v⟫_ℝ = 0) (hxu : ⟪x, u⟫_ℝ = 0) (hxv : ⟪x, v⟫_ℝ = 0)
    (hxuv : ⟪x, cross u v⟫_ℝ = 0)
    (ha : a ∈ Submodule.span ℝ ({1, u, v, u * v} : Set DivisionOctonionReal))
    (hb : b ∈ Submodule.span ℝ ({1, u, v, u * v} : Set DivisionOctonionReal))
    (hc : c ∈ Submodule.span ℝ ({1, u, v, u * v} : Set DivisionOctonionReal))
    (hd : d ∈ Submodule.span ℝ ({1, u, v, u * v} : Set DivisionOctonionReal)) :
    (a + b * x) * (c + d * x) =
      (a * c - ‖x‖ ^ 2 • (star d * b)) + (d * a + b * star c) * x := by
  rw [add_mul, mul_add, mul_add,
    mul_mul_eq_mul_swap_mul_of_mem_span_quat hu hv hx huv hxu hxv hxuv ha hd,
    mul_mul_right_eq_mul_star_mul_of_mem_span_quat hu hv hx huv hxu hxv hxuv hb hc,
    mul_mul_mul_eq_neg_norm_sq_smul_of_mem_span_quat hu hv hx huv hxu hxv hxuv hb hd,
    add_mul, sub_eq_add_neg]
  abel

end DoublingIdentities

end CayleyDickson

/-! ### 3. The automorphism group `DivisionOctonionReal.AlgAut` -/

namespace DivisionOctonionReal

open CayleyDickson

/-- **Real algebra automorphisms of the octonions** ($G_2 = \mathrm{Aut}_{\mathbb{R}}(\mathbb{O})$):
`ℝ`-linear equivalences of `DivisionOctonionReal` preserving `1` and multiplication. -/
structure AlgAut extends DivisionOctonionReal ≃ₗ[ℝ] DivisionOctonionReal where
  /-- An algebra automorphism fixes `1`. -/
  map_one' : toFun 1 = 1
  /-- An algebra automorphism preserves multiplication. -/
  map_mul' : ∀ x y : DivisionOctonionReal, toFun (x * y) = toFun x * toFun y

namespace AlgAut

/-- Injectivity of the forgetful map `AlgAut.toLinearEquiv`. -/
theorem toLinearEquiv_injective :
    Function.Injective
      (toLinearEquiv : AlgAut → DivisionOctonionReal ≃ₗ[ℝ] DivisionOctonionReal) := by
  rintro ⟨e₁, _, _⟩ ⟨e₂, _, _⟩ rfl
  rfl

/-- `EquivLike` instance coercing `DivisionOctonionReal.AlgAut` to functions. -/
instance instEquivLike : EquivLike AlgAut DivisionOctonionReal DivisionOctonionReal where
  coe f := f.toLinearEquiv
  inv f := f.toLinearEquiv.symm
  left_inv f := f.toLinearEquiv.left_inv
  right_inv f := f.toLinearEquiv.right_inv
  coe_injective' _ _ h _ := toLinearEquiv_injective (DFunLike.coe_injective h)

/-- `LinearEquivClass` instance witnessing `ℝ`-linearity of `DivisionOctonionReal.AlgAut`. -/
instance instLinearEquivClass :
    LinearEquivClass AlgAut ℝ DivisionOctonionReal DivisionOctonionReal where
  map_add f := _root_.map_add f.toLinearEquiv
  map_smulₛₗ f := f.toLinearEquiv.map_smul'

/-- `MulEquivClass` instance witnessing multiplicativity of `DivisionOctonionReal.AlgAut`. -/
instance instMulEquivClass :
    MulEquivClass AlgAut DivisionOctonionReal DivisionOctonionReal where
  map_mul f := f.map_mul'

/-- Two automorphisms of `DivisionOctonionReal` are equal if they agree pointwise. -/
@[ext]
theorem ext {f g : AlgAut} (h : ∀ x : DivisionOctonionReal, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp] theorem coe_toLinearEquiv (f : AlgAut) : ⇑f.toLinearEquiv = f := rfl

@[simp] theorem coe_mk (e : DivisionOctonionReal ≃ₗ[ℝ] DivisionOctonionReal) (h1 hmul) :
    ⇑(⟨e, h1, hmul⟩ : AlgAut) = e := rfl

protected theorem bijective (f : AlgAut) : Function.Bijective f := EquivLike.bijective f

protected theorem injective (f : AlgAut) : Function.Injective f := EquivLike.injective f

protected theorem surjective (f : AlgAut) : Function.Surjective f := EquivLike.surjective f

protected theorem map_one (f : AlgAut) : f 1 = 1 := _root_.map_one f

protected theorem map_mul (f : AlgAut) (x y : DivisionOctonionReal) : f (x * y) = f x * f y :=
  _root_.map_mul f x y

protected theorem map_add (f : AlgAut) (x y : DivisionOctonionReal) : f (x + y) = f x + f y :=
  _root_.map_add f x y

theorem map_smul (f : AlgAut) (r : ℝ) (x : DivisionOctonionReal) : f (r • x) = r • f x :=
  _root_.map_smul f r x

/-- Reinterpret `f : AlgAut` as a `DivisionOctonionReal ≃+* DivisionOctonionReal`. -/
def toRingEquiv (f : AlgAut) : DivisionOctonionReal ≃+* DivisionOctonionReal where
  __ := f.toLinearEquiv.toAddEquiv
  map_mul' := f.map_mul'

@[simp] theorem coe_toRingEquiv (f : AlgAut) : ⇑f.toRingEquiv = f := rfl

/-- The identity automorphism of `DivisionOctonionReal`. -/
def refl : AlgAut where
  toLinearEquiv := LinearEquiv.refl ℝ DivisionOctonionReal
  map_one' := rfl
  map_mul' _ _ := rfl

/-- `DivisionOctonionReal.AlgAut` is inhabited by the identity automorphism. -/
instance instInhabited : Inhabited AlgAut := ⟨refl⟩

/-- The inverse of an automorphism of `DivisionOctonionReal`. -/
def symm (f : AlgAut) : AlgAut where
  toLinearEquiv := f.toLinearEquiv.symm
  map_one' := f.injective <| by
    have hap : f (f.toLinearEquiv.symm 1) = 1 := f.toLinearEquiv.apply_symm_apply 1
    simpa [f.map_one] using hap
  map_mul' x y := f.injective <| by
    have hxy : f (f.toLinearEquiv.symm (x * y)) = x * y := f.toLinearEquiv.apply_symm_apply _
    have hx : f (f.toLinearEquiv.symm x) = x := f.toLinearEquiv.apply_symm_apply x
    have hy : f (f.toLinearEquiv.symm y) = y := f.toLinearEquiv.apply_symm_apply y
    change f (f.toLinearEquiv.symm (x * y)) =
      f (f.toLinearEquiv.symm x * f.toLinearEquiv.symm y)
    rw [f.map_mul, hxy, hx, hy]

/-- Composition of automorphisms of `DivisionOctonionReal`. -/
def trans (f g : AlgAut) : AlgAut where
  toLinearEquiv := f.toLinearEquiv.trans g.toLinearEquiv
  map_one' := by change g (f 1) = 1; rw [f.map_one, g.map_one]
  map_mul' x y := by change g (f (x * y)) = g (f x) * g (f y); rw [f.map_mul, g.map_mul]

/-- The group structure on `DivisionOctonionReal.AlgAut`, with `(f * g) x = f (g x)`. -/
instance instGroup : Group AlgAut where
  mul f g := g.trans f
  one := refl
  inv := symm
  mul_assoc _ _ _ := rfl
  one_mul _ := ext fun _ ↦ rfl
  mul_one _ := ext fun _ ↦ rfl
  inv_mul_cancel f := ext fun x ↦ f.toLinearEquiv.symm_apply_apply x

@[simp] theorem coe_one : ⇑(1 : AlgAut) = id := rfl

@[simp] theorem coe_mul (f g : AlgAut) : ⇑(f * g) = f ∘ g := rfl

@[simp] theorem coe_inv (f : AlgAut) : ⇑f⁻¹ = f.symm := rfl

theorem one_apply (x : DivisionOctonionReal) : (1 : AlgAut) x = x := rfl

theorem mul_apply (f g : AlgAut) (x : DivisionOctonionReal) : (f * g) x = f (g x) := rfl

theorem inv_apply (f : AlgAut) (x : DivisionOctonionReal) : f⁻¹ x = f.symm x := rfl

@[simp] theorem apply_symm_apply (f : AlgAut) (x : DivisionOctonionReal) : f (f.symm x) = x :=
  f.toLinearEquiv.apply_symm_apply x

@[simp] theorem symm_apply_apply (f : AlgAut) (x : DivisionOctonionReal) : f.symm (f x) = x :=
  f.toLinearEquiv.symm_apply_apply x

@[simp] theorem symm_symm (f : AlgAut) : f.symm.symm = f := rfl

private theorem smul_one_eq_zero_iff (r : ℝ) : r • (1 : DivisionOctonionReal) = 0 ↔ r = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, zero_smul]⟩
  have hre := congrArg (fun z : DivisionOctonionReal ↦ z.fst.re) h
  simpa using hre

private theorem trace_and_normSq_preserved (f : AlgAut) (x : DivisionOctonionReal) :
    trace (f x) = trace x ∧ normSq (f x) = normSq x := by
  by_cases hscalar : ∃ r : ℝ, x = r • (1 : DivisionOctonionReal)
  · rcases hscalar with ⟨r, rfl⟩
    rw [f.map_smul, f.map_one]
    exact ⟨rfl, rfl⟩
  · have hfx_not_scalar : ¬ ∃ r : ℝ, f x = r • (1 : DivisionOctonionReal) := by
      rintro ⟨r, hr⟩
      apply hscalar
      refine ⟨r, f.injective ?_⟩
      rw [hr, f.map_smul, f.map_one]
    have hmul_self : f (x * x) = f x * f x := f.map_mul x x
    rw [mul_self x, _root_.map_sub, f.map_smul, f.map_smul, f.map_one, mul_self (f x)]
      at hmul_self
    have hdiff : (trace (f x) - trace x) • f x =
        (normSq (f x) - normSq x) • (1 : DivisionOctonionReal) := by
      rw [sub_smul, sub_smul]
      exact sub_eq_sub_iff_sub_eq_sub.mp (by
        calc
          trace (f x) • f x - normSq (f x) • (1 : DivisionOctonionReal)
              = trace x • f x - normSq x • (1 : DivisionOctonionReal) := hmul_self.symm)
    have htrace : trace (f x) - trace x = 0 := by
      by_contra hne
      apply hfx_not_scalar
      refine ⟨(trace (f x) - trace x)⁻¹ * (normSq (f x) - normSq x), ?_⟩
      rw [mul_smul, ← hdiff, inv_smul_smul₀ hne]
    have hnormSq : normSq (f x) - normSq x = 0 := by
      rw [htrace, zero_smul] at hdiff
      exact (smul_one_eq_zero_iff _).mp hdiff.symm
    exact ⟨sub_eq_zero.mp htrace, sub_eq_zero.mp hnormSq⟩

/-- Every automorphism of `DivisionOctonionReal` preserves `trace`. -/
theorem map_trace (f : AlgAut) (x : DivisionOctonionReal) : trace (f x) = trace x :=
  (trace_and_normSq_preserved f x).1

/-- Every automorphism of `DivisionOctonionReal` preserves real parts. -/
@[simp]
theorem map_re (f : AlgAut) (x : DivisionOctonionReal) : (f x).fst.re = x.fst.re := by
  have h := f.map_trace x
  simp only [trace_apply] at h
  linarith

/-- Every automorphism of `DivisionOctonionReal` commutes with conjugation `star`. -/
@[simp]
theorem map_star (f : AlgAut) (x : DivisionOctonionReal) : f (star x) = star (f x) := by
  rw [star_eq_trace_smul_one_sub, star_eq_trace_smul_one_sub, _root_.map_sub, f.map_smul,
    f.map_one, f.map_trace]

/-- Every automorphism of `DivisionOctonionReal` preserves `normSq`. -/
@[simp]
theorem map_normSq (f : AlgAut) (x : DivisionOctonionReal) : normSq (f x) = normSq x :=
  (trace_and_normSq_preserved f x).2

/-- Every automorphism of `DivisionOctonionReal` is an isometry. -/
@[simp]
theorem norm_map (f : AlgAut) (x : DivisionOctonionReal) : ‖f x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_normSq, norm_eq_sqrt_normSq, f.map_normSq]

/-- Every automorphism of `DivisionOctonionReal` preserves the inner product. -/
@[simp]
theorem inner_map (f : AlgAut) (x y : DivisionOctonionReal) : ⟪f x, f y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [real_inner_eq_trace_mul_star, real_inner_eq_trace_mul_star, ← f.map_star, ← f.map_mul,
    f.map_trace]

/-- Automorphisms preserve the imaginary octonion subspace `imaginary ℝ`. -/
theorem map_mem_imaginary (f : AlgAut) (x : DivisionOctonionReal) :
    f x ∈ imaginary ℝ ↔ x ∈ imaginary ℝ := by
  rw [mem_imaginary, mem_imaginary, f.map_trace]

/-- Every automorphism of `DivisionOctonionReal` preserves `imaginaryForm`. -/
@[simp]
theorem map_imaginaryForm (f : AlgAut) (x y : DivisionOctonionReal) :
    imaginaryForm (f x) (f y) = imaginaryForm x y := by
  rw [imaginaryForm_apply, imaginaryForm_apply, ← f.map_mul, f.map_re]

/-- Every automorphism of `DivisionOctonionReal` preserves the cross product `cross`. -/
@[simp]
theorem map_cross (f : AlgAut) (x y : DivisionOctonionReal) :
    f (cross x y) = cross (f x) (f y) := by
  rw [cross_apply, cross_apply, f.map_smul, _root_.map_sub, f.map_mul, f.map_mul]

/-- Every automorphism of `DivisionOctonionReal` preserves the associative `3`-form. -/
@[simp]
theorem map_associativeForm (f : AlgAut) (x y z : DivisionOctonionReal) :
    associativeForm (f x) (f y) (f z) = associativeForm x y z := by
  rw [associativeForm_apply, associativeForm_apply, ← f.map_cross, f.map_imaginaryForm]

/-- Every automorphism of `DivisionOctonionReal` preserves the associator. -/
@[simp]
theorem map_associator (f : AlgAut) (x y z : DivisionOctonionReal) :
    f (associator x y z) = associator (f x) (f y) (f z) := by
  simp only [associator_apply, _root_.map_sub, f.map_mul]

/-- View `f : AlgAut` as a `DivisionOctonionReal ≃ₗᵢ[ℝ] DivisionOctonionReal`. -/
def toLinearIsometryEquiv (f : AlgAut) :
    DivisionOctonionReal ≃ₗᵢ[ℝ] DivisionOctonionReal where
  __ := f.toLinearEquiv
  norm_map' := f.norm_map

@[simp]
theorem coe_toLinearIsometryEquiv (f : AlgAut) : ⇑f.toLinearIsometryEquiv = f :=
  rfl

@[simp]
theorem toLinearIsometryEquiv_one :
    (1 : AlgAut).toLinearIsometryEquiv = 1 :=
  rfl

@[simp]
theorem toLinearIsometryEquiv_mul (f g : AlgAut) :
    (f * g).toLinearIsometryEquiv = f.toLinearIsometryEquiv * g.toLinearIsometryEquiv :=
  rfl

@[simp]
theorem toLinearIsometryEquiv_inv (f : AlgAut) :
    f⁻¹.toLinearIsometryEquiv = f.toLinearIsometryEquiv⁻¹ :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

/-- Restriction of an octonion automorphism `f : AlgAut` to `imaginary ℝ` as a linear isometry
equivalence `imaginary ℝ ≃ₗᵢ[ℝ] imaginary ℝ`. -/
def restrictImag (f : AlgAut) : imaginary ℝ ≃ₗᵢ[ℝ] imaginary ℝ where
  toFun a := ⟨f a.val, (f.map_mem_imaginary a.val).mpr a.property⟩
  invFun a := ⟨f.symm a.val, (f.symm.map_mem_imaginary a.val).mpr a.property⟩
  left_inv a := Subtype.ext (f.symm_apply_apply a.val)
  right_inv a := Subtype.ext (f.apply_symm_apply a.val)
  map_add' a b := Subtype.ext (f.map_add a.val b.val)
  map_smul' r a := Subtype.ext (f.map_smul r a.val)
  norm_map' a := by
    change ‖(⟨f a.val, (f.map_mem_imaginary a.val).mpr a.property⟩ : imaginary ℝ)‖ = ‖a‖
    rw [← Submodule.norm_coe ⟨f a.val, (f.map_mem_imaginary a.val).mpr a.property⟩,
      ← Submodule.norm_coe a]
    exact f.norm_map a.val

@[simp]
theorem coe_restrictImag_apply (f : AlgAut) (a : imaginary ℝ) :
    (f.restrictImag a : DivisionOctonionReal) = f a.val :=
  rfl

@[simp]
theorem restrictImag_one : (1 : AlgAut).restrictImag = 1 :=
  LinearIsometryEquiv.ext fun _ ↦ Subtype.ext rfl

@[simp]
theorem restrictImag_mul (f g : AlgAut) :
    (f * g).restrictImag = f.restrictImag * g.restrictImag :=
  LinearIsometryEquiv.ext fun _ ↦ Subtype.ext rfl

@[simp]
theorem restrictImag_inv (f : AlgAut) :
    f⁻¹.restrictImag = f.restrictImag⁻¹ :=
  LinearIsometryEquiv.ext fun _ ↦ Subtype.ext rfl

/-- An octonion automorphism is uniquely determined by its restriction to `imaginary ℝ`. -/
theorem restrictImag_injective : Function.Injective restrictImag := by
  intro f g h
  apply AlgAut.ext
  intro x
  let xim : DivisionOctonionReal := x - x.fst.re • (1 : DivisionOctonionReal)
  have hxim : xim ∈ imaginary ℝ := by
    rw [mem_imaginary_iff_re]
    simp [xim]
  have hx : x = x.fst.re • (1 : DivisionOctonionReal) + xim := by
    simp [xim]
  have him : f xim = g xim := by
    have h' := congrArg
      (fun e : imaginary ℝ ≃ₗᵢ[ℝ] imaginary ℝ ↦ (e ⟨xim, hxim⟩ : DivisionOctonionReal)) h
    simpa using h'
  rw [hx, f.map_add, g.map_add, f.map_smul, g.map_smul, f.map_one, g.map_one, him]

/-- Every automorphism of `DivisionOctonionReal` commutes with `imaginaryCross`. -/
@[simp]
theorem map_imaginaryCross (f : AlgAut) (a b : imaginary ℝ) :
    f.restrictImag (imaginaryCross a b) = imaginaryCross (f.restrictImag a) (f.restrictImag b) := by
  ext1
  exact f.map_cross a.val b.val

/-- Every automorphism of `DivisionOctonionReal` maps `quatSubalgebraImag a b` to
`quatSubalgebraImag (f.restrictImag a) (f.restrictImag b)`. -/
@[simp]
theorem map_quatSubalgebraImag (f : AlgAut) (a b : imaginary ℝ) :
    (quatSubalgebraImag a b).map (f.restrictImag : imaginary ℝ →ₗ[ℝ] imaginary ℝ) =
      quatSubalgebraImag (f.restrictImag a) (f.restrictImag b) := by
  rw [quatSubalgebraImag_def, quatSubalgebraImag_def, Submodule.map_span, Set.image_insert_eq,
    Set.image_insert_eq, Set.image_singleton]
  simp

private theorem eq_re_smul_one_of_comm_generators {z : DivisionOctonionReal}
    (hi : z * ⟨⟨0, 1, 0, 0⟩, 0⟩ = ⟨⟨0, 1, 0, 0⟩, 0⟩ * z)
    (hj : z * ⟨⟨0, 0, 1, 0⟩, 0⟩ = ⟨⟨0, 0, 1, 0⟩, 0⟩ * z)
    (hl : z * ⟨0, 1⟩ = ⟨0, 1⟩ * z) :
    z = z.fst.re • (1 : DivisionOctonionReal) := by
  have hi1 := congrArg (fun w : DivisionOctonionReal ↦ w.fst.imJ) hi
  have hi2 := congrArg (fun w : DivisionOctonionReal ↦ w.fst.imK) hi
  have hi3 := congrArg (fun w : DivisionOctonionReal ↦ w.snd.re) hi
  have hi4 := congrArg (fun w : DivisionOctonionReal ↦ w.snd.imI) hi
  have hi5 := congrArg (fun w : DivisionOctonionReal ↦ w.snd.imJ) hi
  have hi6 := congrArg (fun w : DivisionOctonionReal ↦ w.snd.imK) hi
  have hj1 := congrArg (fun w : DivisionOctonionReal ↦ w.fst.imI) hj
  have hl1 := congrArg (fun w : DivisionOctonionReal ↦ w.snd.imI) hl
  simp only [mul_fst, mul_snd, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, star_zero, mul_zero, zero_mul, sub_zero, zero_sub, add_zero, zero_add,
    mul_one, one_mul] at hi1 hi2 hi3 hi4 hi5 hi6 hj1 hl1
  ext <;> simp <;> linarith

private theorem ringEquiv_map_smul (φ : DivisionOctonionReal ≃+* DivisionOctonionReal)
    (r : ℝ) (x : DivisionOctonionReal) : φ (r • x) = r • φ x := by
  have hcenter (s : ℝ) : φ (s • (1 : DivisionOctonionReal)) =
      (φ (s • (1 : DivisionOctonionReal))).fst.re • (1 : DivisionOctonionReal) := by
    have hcomm (y : DivisionOctonionReal) :
        φ (s • (1 : DivisionOctonionReal)) * y = y * φ (s • (1 : DivisionOctonionReal)) := by
      obtain ⟨w, rfl⟩ := φ.surjective y
      rw [← _root_.map_mul, ← _root_.map_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    exact eq_re_smul_one_of_comm_generators (hcomm _) (hcomm _) (hcomm _)
  let σ : ℝ →+* ℝ :=
    { toFun := fun s ↦ (φ (s • (1 : DivisionOctonionReal))).fst.re
      map_one' := by simp
      map_mul' := fun s t ↦ by
        have hst : (s * t) • (1 : DivisionOctonionReal) =
            (s • (1 : DivisionOctonionReal)) * (t • (1 : DivisionOctonionReal)) := by
          rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]
        rw [hst, _root_.map_mul]
        nth_rw 1 [hcenter s, hcenter t]
        simp [mul_smul_comm, mul_comm]
      map_zero' := by simp
      map_add' := fun s t ↦ by
        rw [add_smul, _root_.map_add, add_fst, QuaternionAlgebra.re_add] }
  have hσ : σ = RingHom.id ℝ := Subsingleton.elim _ _
  have hr : (φ (r • (1 : DivisionOctonionReal))).fst.re = r := DFunLike.congr_fun hσ r
  have hsmul_one : φ (r • (1 : DivisionOctonionReal)) = r • (1 : DivisionOctonionReal) := by
    rw [hcenter r, hr]
  calc
    φ (r • x) = φ ((r • (1 : DivisionOctonionReal)) * x) := by rw [smul_mul_assoc, one_mul]
    _ = φ (r • (1 : DivisionOctonionReal)) * φ x := _root_.map_mul φ _ _
    _ = r • φ x := by rw [hsmul_one, smul_mul_assoc, one_mul]

/-- Every ring automorphism of `DivisionOctonionReal` is automatically `ℝ`-linear, hence upgrades
to `AlgAut`. -/
def ofRingEquiv (φ : DivisionOctonionReal ≃+* DivisionOctonionReal) : AlgAut where
  toLinearEquiv :=
    { __ := φ.toAddEquiv
      map_smul' := fun r x ↦ by
        change φ (r • x) = r • φ x
        exact ringEquiv_map_smul φ r x }
  map_one' := _root_.map_one φ
  map_mul' := _root_.map_mul φ

@[simp]
theorem coe_ofRingEquiv (φ : DivisionOctonionReal ≃+* DivisionOctonionReal) :
    ⇑(ofRingEquiv φ) = φ :=
  rfl

@[simp]
theorem ofRingEquiv_symm (φ : DivisionOctonionReal ≃+* DivisionOctonionReal) :
    ofRingEquiv φ.symm = (ofRingEquiv φ)⁻¹ :=
  rfl

@[simp]
theorem ofRingEquiv_toRingEquiv (f : AlgAut) : ofRingEquiv f.toRingEquiv = f :=
  ext fun _ ↦ rfl

end AlgAut

/-! ### 4. Cayley--Dickson doubling automorphisms and $G_2$-transitivity -/

section CayleyDoublingAut

private noncomputable def quatExpr (u v : imaginary ℝ) (q : ℍ) : DivisionOctonionReal :=
  q.re • (1 : DivisionOctonionReal) + q.imI • u.val + q.imJ • v.val + q.imK • (u.val * v.val)

private theorem quatExpr_add (u v : imaginary ℝ) (p q : ℍ) :
    quatExpr u v (p + q) = quatExpr u v p + quatExpr u v q := by
  simp only [quatExpr, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
    QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add, add_smul]
  abel

private theorem quatExpr_smul (u v : imaginary ℝ) (r : ℝ) (p : ℍ) :
    quatExpr u v (r • p) = r • quatExpr u v p := by
  simp only [quatExpr, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
    QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, smul_eq_mul, smul_add, smul_smul]

private theorem quatExpr_zero (u v : imaginary ℝ) : quatExpr u v 0 = 0 := by
  simp [quatExpr]

private theorem quatExpr_one (u v : imaginary ℝ) : quatExpr u v 1 = 1 := by
  simp [quatExpr]

private theorem quatExpr_mem_span (u v : imaginary ℝ) (q : ℍ) :
    quatExpr u v q ∈ Submodule.span ℝ ({1, u.val, v.val,
      u.val * v.val} : Set DivisionOctonionReal) := by
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;>
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

private theorem quatExpr_star {u v : imaginary ℝ} (huv : ⟪u, v⟫_ℝ = 0) (q : ℍ) :
    quatExpr u v (star q) = star (quatExpr u v q) := by
  have huv' : ⟪u.val, v.val⟫_ℝ = 0 := by rwa [← Submodule.coe_inner]
  have huv_mem : u.val * v.val ∈ imaginary ℝ := by
    rw [mul_eq_cross_of_inner_eq_zero u.property v.property huv']
    exact cross_mem_imaginary u.val v.val
  simp only [quatExpr, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, star_add, CayleyDickson.star_smul, star_one,
    mem_imaginary_iff_star_eq_neg.mp u.property, mem_imaginary_iff_star_eq_neg.mp v.property,
    mem_imaginary_iff_star_eq_neg.mp huv_mem, neg_smul, smul_neg]

private theorem quatExpr_mul {u v : imaginary ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫_ℝ = 0) (p q : ℍ) :
    quatExpr u v (p * q) = quatExpr u v p * quatExpr u v q := by
  have huv' : ⟪u.val, v.val⟫_ℝ = 0 := by rwa [← Submodule.coe_inner]
  have hu1 : ‖u.val‖ = 1 := by rwa [Submodule.norm_coe]
  have hv1 : ‖v.val‖ = 1 := by rwa [Submodule.norm_coe]
  have hu_sq : u.val * u.val = -1 := by
    rw [mul_self_of_mem_imaginary u.property, hu1, one_pow, neg_smul, one_smul]
  have hv_sq : v.val * v.val = -1 := by
    rw [mul_self_of_mem_imaginary v.property, hv1, one_pow, neg_smul, one_smul]
  have huv_mem : u.val * v.val ∈ imaginary ℝ := by
    rw [mul_eq_cross_of_inner_eq_zero u.property v.property huv']
    exact cross_mem_imaginary u.val v.val
  have hk_norm : ‖u.val * v.val‖ = 1 := by rw [norm_mul, hu1, hv1, mul_one]
  have hk_sq : (u.val * v.val) * (u.val * v.val) = -1 := by
    rw [mul_self_of_mem_imaginary huv_mem, hk_norm, one_pow, neg_smul, one_smul]
  have hvu : v.val * u.val = -(u.val * v.val) :=
    mul_eq_neg_mul_swap_of_inner_eq_zero v.property u.property (by rwa [real_inner_comm])
  have huk : u.val * (u.val * v.val) = -v.val := by
    rw [← left_alternative, hu_sq, neg_mul, one_mul]
  have hku : (u.val * v.val) * u.val = v.val := by
    rw [mul_eq_neg_mul_swap_of_inner_eq_zero u.property v.property huv', neg_mul, right_alternative,
      hu_sq,
      mul_neg, mul_one, neg_neg]
  have hkv : (u.val * v.val) * v.val = -u.val := by
    rw [right_alternative, hv_sq, mul_neg, mul_one]
  have hvk : v.val * (u.val * v.val) = u.val := by
    rw [mul_eq_neg_mul_swap_of_inner_eq_zero u.property v.property huv', mul_neg,
      ← left_alternative,
      hv_sq,
      neg_mul, one_mul, neg_neg]
  simp only [quatExpr, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    hu_sq, hv_sq, hk_sq, hvu, huk, hku, hkv, hvk]
  simp only [sub_smul, add_smul]
  module

private theorem cayleyDoubling_norm {u v ℓ : imaginary ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0)
    (hℓ : ‖ℓ‖ = 1) (hℓ_orth : ℓ ∈ (quatSubalgebraImag u v)ᗮ) (x : DivisionOctonionReal) :
    ‖quatExpr u v x.fst + quatExpr u v x.snd * ℓ.val‖ = ‖x‖ := by
  have hℓu : ⟪ℓ.val, u.val⟫_ℝ = 0 := by
    rw [← Submodule.coe_inner]
    exact (mem_orthogonal_quatSubalgebraImag_iff u v ℓ).mp hℓ_orth |>.1
  have hℓv : ⟪ℓ.val, v.val⟫_ℝ = 0 := by
    rw [← Submodule.coe_inner]
    exact (mem_orthogonal_quatSubalgebraImag_iff u v ℓ).mp hℓ_orth |>.2.1
  have hℓuv : ⟪ℓ.val, cross u.val v.val⟫_ℝ = 0 := by
    rw [← coe_imaginaryCross u v, ← Submodule.coe_inner]
    exact (mem_orthogonal_quatSubalgebraImag_iff u v ℓ).mp hℓ_orth |>.2.2
  have hℓ1 : ‖ℓ.val‖ = 1 := by rwa [Submodule.norm_coe]
  let A := quatExpr u v x.fst
  let B := quatExpr u v x.snd
  have hBA_mem : star B * A ∈
      Submodule.span ℝ ({1, u.val, v.val, u.val * v.val} : Set DivisionOctonionReal) :=
    mem_quatSpan_mul (mem_quatSpan_star (quatExpr_mem_span u v x.snd)) (quatExpr_mem_span u v x.fst)
  have h_inner_span : ∀ z ∈ Submodule.span ℝ ({1, u.val, v.val,
    u.val * v.val} : Set DivisionOctonionReal),
      ⟪z, ℓ.val⟫_ℝ = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact one_inner_of_mem_imaginary ℓ.property
      · rw [real_inner_comm]; exact hℓu
      · rw [real_inner_comm]; exact hℓv
      · rw [mul_eq_cross_of_inner_eq_zero u.property v.property (by rwa [← Submodule.coe_inner]),
          real_inner_comm]
        exact hℓuv
    | zero => exact inner_zero_left _
    | add y₁ y₂ _ _ hy₁ hy₂ => rw [inner_add_left, hy₁, hy₂, add_zero]
    | smul r y _ hy => rw [inner_smul_left, hy, mul_zero]
  have horth : ⟪A, B * ℓ.val⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_mul_left_adj, real_inner_comm, h_inner_span (star B * A) hBA_mem]
  have hq_norm (q : ℍ) : ‖quatExpr u v q‖ ^ 2 = ‖q‖ ^ 2 := by
    have hq_self : q * star q = Quaternion.normSq q • (1 : ℍ) := by
      ext <;> simp [Quaternion.normSq_def'] <;> ring
    have hsq : normSq (quatExpr u v q) • (1 : DivisionOctonionReal) =
        Quaternion.normSq q • (1 : DivisionOctonionReal) := by
      rw [← self_mul_star, ← quatExpr_star huv, ← quatExpr_mul hu hv huv,
        hq_self, quatExpr_smul, quatExpr_one]
    have hnsq : normSq (quatExpr u v q) = Quaternion.normSq q := by
      have hre := congrArg (fun z : DivisionOctonionReal ↦ z.fst.re) hsq
      simpa using hre
    rw [norm_sq_eq_normSq, hnsq, Quaternion.normSq_eq_norm_mul_self, sq]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  change ‖A + B * ℓ.val‖ ^ 2 = ‖x‖ ^ 2
  rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_mul, mul_pow, hℓ1, one_pow, mul_one,
    hq_norm x.fst, hq_norm x.snd, norm_sq_eq]

private theorem cayleyDoubling_mul {u v ℓ : imaginary ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0)
    (hℓ : ‖ℓ‖ = 1) (hℓ_orth : ℓ ∈ (quatSubalgebraImag u v)ᗮ) (x y : DivisionOctonionReal) :
    quatExpr u v (x * y).fst + quatExpr u v (x * y).snd * ℓ.val =
      (quatExpr u v x.fst + quatExpr u v x.snd * ℓ.val) *
        (quatExpr u v y.fst + quatExpr u v y.snd * ℓ.val) := by
  have hℓu : ⟪ℓ.val, u.val⟫_ℝ = 0 := by
    rw [← Submodule.coe_inner]
    exact (mem_orthogonal_quatSubalgebraImag_iff u v ℓ).mp hℓ_orth |>.1
  have hℓv : ⟪ℓ.val, v.val⟫_ℝ = 0 := by
    rw [← Submodule.coe_inner]
    exact (mem_orthogonal_quatSubalgebraImag_iff u v ℓ).mp hℓ_orth |>.2.1
  have hℓuv : ⟪ℓ.val, cross u.val v.val⟫_ℝ = 0 := by
    rw [← coe_imaginaryCross u v, ← Submodule.coe_inner]
    exact (mem_orthogonal_quatSubalgebraImag_iff u v ℓ).mp hℓ_orth |>.2.2
  have hℓ1 : ‖ℓ.val‖ = 1 := by rwa [Submodule.norm_coe]
  rw [cayley_doubling_mul u.property v.property ℓ.property (by rwa
    [← Submodule.coe_inner]) hℓu hℓv hℓuv
    (quatExpr_mem_span u v x.fst) (quatExpr_mem_span u v x.snd)
    (quatExpr_mem_span u v y.fst) (quatExpr_mem_span u v y.snd)]
  rw [hℓ1, one_pow, one_smul, mul_fst, mul_snd,
    show ∀ p q : ℍ, quatExpr u v (p - q) = quatExpr u v p - quatExpr u v q by
      intro p q; rw [sub_eq_add_neg, quatExpr_add, show (-q : ℍ) = (-1 : ℝ) • q by simp,
        quatExpr_smul, neg_one_smul, sub_eq_add_neg],
    quatExpr_add, quatExpr_mul hu hv huv, quatExpr_mul hu hv huv, quatExpr_mul hu hv huv,
    quatExpr_mul hu hv huv, quatExpr_star huv, quatExpr_star huv]

/-- **Explicit Cayley--Dickson doubling automorphism** of `DivisionOctonionReal` associated to an
orthonormal Cayley triple `(u, v, ℓ)` in `imaginary ℝ` with `ℓ ∈ (quatSubalgebraImag u v)ᗮ`. It
sends the standard generators `(⟨⟨0,1,0,0⟩,0⟩, ⟨⟨0,0,1,0⟩,0⟩, ⟨⟨0,0,0,1⟩,0⟩, ⟨0,1⟩)` to
`(u, v, u * v, ℓ)`. -/
noncomputable def cayleyDoublingAut {u v ℓ : imaginary ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0)
    (hℓ : ‖ℓ‖ = 1) (hℓ_orth : ℓ ∈ (quatSubalgebraImag u v)ᗮ) :
    AlgAut :=
  let L : DivisionOctonionReal →ₗ[ℝ] DivisionOctonionReal :=
    { toFun := fun x ↦
        (x.fst.re • (1 : DivisionOctonionReal) + x.fst.imI • u.val + x.fst.imJ • v.val +
          x.fst.imK • (u.val * v.val)) +
        (x.snd.re • (1 : DivisionOctonionReal) + x.snd.imI • u.val + x.snd.imJ • v.val +
          x.snd.imK • (u.val * v.val)) * ℓ.val
      map_add' := fun x y ↦ by
        change quatExpr u v (x + y).fst + quatExpr u v (x + y).snd * ℓ.val =
          (quatExpr u v x.fst + quatExpr u v x.snd * ℓ.val) +
            (quatExpr u v y.fst + quatExpr u v y.snd * ℓ.val)
        rw [add_fst, add_snd, quatExpr_add, quatExpr_add, add_mul]
        abel
      map_smul' := fun r x ↦ by
        change quatExpr u v (r • x).fst + quatExpr u v (r • x).snd * ℓ.val =
          r • (quatExpr u v x.fst + quatExpr u v x.snd * ℓ.val)
        rw [smul_fst, smul_snd, quatExpr_smul, quatExpr_smul, smul_mul_assoc, smul_add] }
  have hinj : Function.Injective L := by
    intro x y hxy
    have h0 : L (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hnorm : ‖L (x - y)‖ = ‖x - y‖ :=
      cayleyDoubling_norm hu hv huv hℓ hℓ_orth (x - y)
    have hn : ‖x - y‖ = 0 := by rw [← hnorm, h0, norm_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  { toLinearEquiv := LinearEquiv.ofBijective L ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    map_one' := by
      change quatExpr u v 1 + quatExpr u v 0 * ℓ.val = 1
      rw [quatExpr_one, quatExpr_zero, zero_mul]
      exact add_zero 1
    map_mul' := fun x y ↦ by exact cayleyDoubling_mul hu hv huv hℓ hℓ_orth x y }

/-- Explicit evaluation formula for `cayleyDoublingAut` on `⟨a, b⟩`. -/
theorem cayleyDoublingAut_apply {u v ℓ : imaginary ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0)
    (hℓ : ‖ℓ‖ = 1) (hℓ_orth : ℓ ∈ (quatSubalgebraImag u v)ᗮ) (a b : ℍ) :
    cayleyDoublingAut hu hv huv hℓ hℓ_orth ⟨a, b⟩ =
      (a.re • (1 : DivisionOctonionReal) + a.imI • u.val + a.imJ • v.val +
        a.imK • (u.val * v.val)) +
        (b.re • (1 : DivisionOctonionReal) + b.imI • u.val + b.imJ • v.val +
          b.imK • (u.val * v.val)) * ℓ.val :=
  rfl

@[simp] theorem cayleyDoublingAut_apply_i {u v ℓ : imaginary ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0)
    (hℓ : ‖ℓ‖ = 1) (hℓ_orth : ℓ ∈ (quatSubalgebraImag u v)ᗮ) :
    cayleyDoublingAut hu hv huv hℓ hℓ_orth ⟨⟨0, 1, 0, 0⟩, 0⟩ = u.val := by
  rw [cayleyDoublingAut_apply]; simp

@[simp] theorem cayleyDoublingAut_apply_j {u v ℓ : imaginary ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0)
    (hℓ : ‖ℓ‖ = 1) (hℓ_orth : ℓ ∈ (quatSubalgebraImag u v)ᗮ) :
    cayleyDoublingAut hu hv huv hℓ hℓ_orth ⟨⟨0, 0, 1, 0⟩, 0⟩ = v.val := by
  rw [cayleyDoublingAut_apply]; simp

@[simp] theorem cayleyDoublingAut_apply_k {u v ℓ : imaginary ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0)
    (hℓ : ‖ℓ‖ = 1) (hℓ_orth : ℓ ∈ (quatSubalgebraImag u v)ᗮ) :
    cayleyDoublingAut hu hv huv hℓ hℓ_orth ⟨⟨0, 0, 0, 1⟩, 0⟩ = u.val * v.val := by
  rw [cayleyDoublingAut_apply]; simp

@[simp] theorem cayleyDoublingAut_apply_l {u v ℓ : imaginary ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0)
    (hℓ : ‖ℓ‖ = 1) (hℓ_orth : ℓ ∈ (quatSubalgebraImag u v)ᗮ) :
    cayleyDoublingAut hu hv huv hℓ hℓ_orth ⟨0, 1⟩ = ℓ.val := by
  rw [cayleyDoublingAut_apply]; simp

end CayleyDoublingAut

/-! ### 5. $G_2$-transitivity and nontriviality -/

private theorem exists_unit_mem_orthogonal_of_finrank_lt {W : Submodule ℝ (imaginary ℝ)}
    (hW : finrank ℝ W < 7) : ∃ w : imaginary ℝ, ‖w‖ = 1 ∧ w ∈ Wᗮ := by
  have hsum : finrank ℝ W + finrank ℝ Wᗮ = finrank ℝ (imaginary ℝ) :=
    W.finrank_add_finrank_orthogonal
  rw [finrank_imaginary ℝ] at hsum
  have hpos : 0 < finrank ℝ Wᗮ := by omega
  have hnt : Nontrivial Wᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) hpos
  obtain ⟨z, hz⟩ := exists_ne (0 : Wᗮ)
  have hz_ne : (z : imaginary ℝ) ≠ 0 := fun h ↦ hz (Subtype.ext h)
  refine ⟨‖(z : imaginary ℝ)‖⁻¹ • (z : imaginary ℝ), norm_smul_inv_norm hz_ne,
    Wᗮ.smul_mem _ z.property⟩

private theorem exists_cayleyTriple_of_unit (u : imaginary ℝ) :
    ∃ v ℓ : imaginary ℝ, ‖v‖ = 1 ∧ ⟪u, v⟫_ℝ = 0 ∧ ‖ℓ‖ = 1 ∧ ℓ ∈ (quatSubalgebraImag u v)ᗮ := by
  have hspan_u : finrank ℝ (ℝ ∙ u) < 7 := by
    classical
    exact (finrank_span_le_card ({u} : Set (imaginary ℝ))).trans_lt (by norm_num)
  obtain ⟨v, hv_norm, hv_orth⟩ := exists_unit_mem_orthogonal_of_finrank_lt hspan_u
  have huv : ⟪u, v⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal
    (Submodule.mem_span_singleton_self u) hv_orth
  have hspan_uv : finrank ℝ (quatSubalgebraImag u v) < 7 :=
    (finrank_quatSubalgebraImag_le u v).trans_lt (by norm_num)
  obtain ⟨ℓ, hℓ_norm, hℓ_orth⟩ := exists_unit_mem_orthogonal_of_finrank_lt hspan_uv
  exact ⟨v, ℓ, hv_norm, huv, hℓ_norm, hℓ_orth⟩

private theorem exists_cayleyTriple_of_orthonormal (u v : imaginary ℝ) :
    ∃ ℓ : imaginary ℝ, ‖ℓ‖ = 1 ∧ ℓ ∈ (quatSubalgebraImag u v)ᗮ := by
  have hspan_uv : finrank ℝ (quatSubalgebraImag u v) < 7 :=
    (finrank_quatSubalgebraImag_le u v).trans_lt (by norm_num)
  exact exists_unit_mem_orthogonal_of_finrank_lt hspan_uv

namespace AlgAut

/-- **$G_2$-transitivity on Cayley triples**: any two Cayley triples `(u, v, ℓ)` and `(u', v', ℓ')`
in `imaginary ℝ` are carried to each other by an octonion automorphism. -/
theorem exists_map_cayleyTriple {u v ℓ u' v' ℓ' : imaginary ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0)
    (hℓ : ‖ℓ‖ = 1) (hℓ_orth : ℓ ∈ (quatSubalgebraImag u v)ᗮ)
    (hu' : ‖u'‖ = 1) (hv' : ‖v'‖ = 1) (huv' : ⟪u', v'⟫_ℝ = 0)
    (hℓ' : ‖ℓ'‖ = 1) (hℓ'_orth : ℓ' ∈ (quatSubalgebraImag u' v')ᗮ) :
    ∃ f : AlgAut, f.restrictImag u = u' ∧ f.restrictImag v = v' ∧ f.restrictImag ℓ = ℓ' := by
  let g₁ := cayleyDoublingAut hu hv huv hℓ hℓ_orth
  let g₂ := cayleyDoublingAut hu' hv' huv' hℓ' hℓ'_orth
  refine ⟨g₂ * g₁⁻¹, ?_, ?_, ?_⟩
  · ext1
    have h1 : g₁ ⟨⟨0, 1, 0, 0⟩, 0⟩ = u.val := cayleyDoublingAut_apply_i hu hv huv hℓ hℓ_orth
    have h2 : g₂ ⟨⟨0, 1, 0, 0⟩, 0⟩ = u'.val := cayleyDoublingAut_apply_i hu' hv' huv' hℓ' hℓ'_orth
    simp only [coe_restrictImag_apply, mul_apply, inv_apply, ← h1, symm_apply_apply, h2]
  · ext1
    have h1 : g₁ ⟨⟨0, 0, 1, 0⟩, 0⟩ = v.val := cayleyDoublingAut_apply_j hu hv huv hℓ hℓ_orth
    have h2 : g₂ ⟨⟨0, 0, 1, 0⟩, 0⟩ = v'.val := cayleyDoublingAut_apply_j hu' hv' huv' hℓ' hℓ'_orth
    simp only [coe_restrictImag_apply, mul_apply, inv_apply, ← h1, symm_apply_apply, h2]
  · ext1
    have h1 : g₁ ⟨0, 1⟩ = ℓ.val := cayleyDoublingAut_apply_l hu hv huv hℓ hℓ_orth
    have h2 : g₂ ⟨0, 1⟩ = ℓ'.val := cayleyDoublingAut_apply_l hu' hv' huv' hℓ' hℓ'_orth
    simp only [coe_restrictImag_apply, mul_apply, inv_apply, ← h1, symm_apply_apply, h2]

/-- **$G_2$-transitivity on pairs**: any two pairs `(a, b)` and `(a', b')` in `imaginary ℝ` with
`‖a‖ = ‖a'‖`, `‖b‖ = ‖b'‖`, and `⟪a, b⟫_ℝ = ⟪a', b'⟫_ℝ` (whether linearly independent or collinear)
are related by an automorphism `f : AlgAut`. -/
theorem exists_map_pair_eq {a b a' b' : imaginary ℝ}
    (ha : ‖a‖ = ‖a'‖) (hb : ‖b‖ = ‖b'‖) (hab : ⟪a, b⟫_ℝ = ⟪a', b'⟫_ℝ) :
    ∃ f : AlgAut, f.restrictImag a = a' ∧ f.restrictImag b = b' := by
  by_cases ha0 : a = 0
  · subst ha0
    have ha'0 : a' = 0 := norm_eq_zero.mp (by rw [← ha, norm_zero])
    subst ha'0
    by_cases hb0 : b = 0
    · subst hb0
      have hb'0 : b' = 0 := norm_eq_zero.mp (by rw [← hb, norm_zero])
      subst hb'0
      exact ⟨1, map_zero _, map_zero _⟩
    · have hb'0 : b' ≠ 0 := fun h ↦ hb0 (norm_eq_zero.mp (by rw [hb, h, norm_zero]))
      let u := ‖b‖⁻¹ • b
      let u' := ‖b'‖⁻¹ • b'
      have hu : ‖u‖ = 1 := norm_smul_inv_norm hb0
      have hu' : ‖u'‖ = 1 := norm_smul_inv_norm hb'0
      obtain ⟨v, ℓ, hv, huv, hℓ, hℓ_orth⟩ := exists_cayleyTriple_of_unit u
      obtain ⟨v', ℓ', hv', huv', hℓ', hℓ'_orth⟩ := exists_cayleyTriple_of_unit u'
      obtain ⟨f, hfu, _, _⟩ :=
        exists_map_cayleyTriple hu hv huv hℓ hℓ_orth hu' hv' huv' hℓ' hℓ'_orth
      refine ⟨f, map_zero f.restrictImag, ?_⟩
      have hb_eq : b = ‖b‖ • u := (smul_inv_smul₀ (norm_ne_zero_iff.mpr hb0) b).symm
      have hb'_eq : b' = ‖b‖ • u' := by
        rw [hb]
        exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr hb'0) b').symm
      rw [hb_eq, hb'_eq, _root_.map_smul, hfu]
  · have ha'0 : a' ≠ 0 := fun h ↦ ha0 (norm_eq_zero.mp (by rw [ha, h, norm_zero]))
    let u := ‖a‖⁻¹ • a
    let u' := ‖a'‖⁻¹ • a'
    have hu : ‖u‖ = 1 := norm_smul_inv_norm ha0
    have hu' : ‖u'‖ = 1 := norm_smul_inv_norm ha'0
    have ha_eq : a = ‖a‖ • u := (smul_inv_smul₀ (norm_ne_zero_iff.mpr ha0) a).symm
    have ha'_eq : a' = ‖a‖ • u' := by
      rw [ha]
      exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr ha'0) a').symm
    let c : ℝ := ⟪b, u⟫_ℝ
    have hc' : ⟪b', u'⟫_ℝ = c := by
      simp only [c, u, u', inner_smul_right]
      rw [← ha, real_inner_comm a' b', ← hab, real_inner_comm a b]
    let r := b - c • u
    let r' := b' - c • u'
    have hru : ⟪u, r⟫_ℝ = 0 := by
      simp only [r, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow,
        mul_one, ← real_inner_comm b u, c, sub_self]
    have hru' : ⟪u', r'⟫_ℝ = 0 := by
      simp only [r', inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu', one_pow,
        mul_one, real_inner_comm b' u', hc', sub_self]
    have hr_norm : ‖r‖ = ‖r'‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
      simp only [r, r', norm_sub_sq_real, inner_smul_right, hu, hu', norm_smul, Real.norm_eq_abs,
        sq_abs, mul_one, c, hc', hb]
    by_cases hr0 : r = 0
    · have hr'0 : r' = 0 := norm_eq_zero.mp (by rw [← hr_norm, hr0, norm_zero])
      have hb_eq : b = c • u := sub_eq_zero.mp hr0
      have hb'_eq : b' = c • u' := sub_eq_zero.mp hr'0
      obtain ⟨v, ℓ, hv, huv, hℓ, hℓ_orth⟩ := exists_cayleyTriple_of_unit u
      obtain ⟨v', ℓ', hv', huv', hℓ', hℓ'_orth⟩ := exists_cayleyTriple_of_unit u'
      obtain ⟨f, hfu, _, _⟩ :=
        exists_map_cayleyTriple hu hv huv hℓ hℓ_orth hu' hv' huv' hℓ' hℓ'_orth
      refine ⟨f, ?_, ?_⟩
      · rw [ha_eq, ha'_eq, _root_.map_smul f.restrictImag ‖a‖ u, hfu]
      · rw [hb_eq, hb'_eq, _root_.map_smul f.restrictImag c u, hfu]
    · have hr'0 : r' ≠ 0 := fun h ↦ hr0 (norm_eq_zero.mp (by rw [hr_norm, h, norm_zero]))
      let v := ‖r‖⁻¹ • r
      let v' := ‖r'‖⁻¹ • r'
      have hv : ‖v‖ = 1 := norm_smul_inv_norm hr0
      have hv' : ‖v'‖ = 1 := norm_smul_inv_norm hr'0
      have huv : ⟪u, v⟫_ℝ = 0 := by simp [v, inner_smul_right, hru]
      have huv' : ⟪u', v'⟫_ℝ = 0 := by simp [v', inner_smul_right, hru']
      obtain ⟨ℓ, hℓ, hℓ_orth⟩ := exists_cayleyTriple_of_orthonormal u v
      obtain ⟨ℓ', hℓ', hℓ'_orth⟩ := exists_cayleyTriple_of_orthonormal u' v'
      obtain ⟨f, hfu, hfv, _⟩ :=
        exists_map_cayleyTriple hu hv huv hℓ hℓ_orth hu' hv' huv' hℓ' hℓ'_orth
      refine ⟨f, ?_, ?_⟩
      · rw [ha_eq, ha'_eq, _root_.map_smul f.restrictImag ‖a‖ u, hfu]
      · have hb_eq : b = c • u + ‖r‖ • v := by
          simp only [v, smul_inv_smul₀ (norm_ne_zero_iff.mpr hr0), r]
          abel
        have hb'_eq : b' = c • u' + ‖r‖ • v' := by
          rw [hr_norm]
          simp only [v', smul_inv_smul₀ (norm_ne_zero_iff.mpr hr'0), r']
          abel
        rw [hb_eq, hb'_eq, _root_.map_add f.restrictImag,
          _root_.map_smul f.restrictImag c u,
          _root_.map_smul f.restrictImag ‖r‖ v, hfu, hfv]

/-- **$G_2$-transitivity on spheres in $\mathrm{Im}\,\mathbb{O}$** (in particular on $S^6$):
any two imaginary octonions of equal norm are mapped to each other by an octonion automorphism. -/
theorem exists_map_eq_of_norm_eq {a a' : imaginary ℝ} (ha : ‖a‖ = ‖a'‖) :
    ∃ f : AlgAut, f.restrictImag a = a' :=
  let ⟨f, hf, _⟩ := exists_map_pair_eq (b := (0 : imaginary ℝ)) (b' := 0) ha rfl (by simp)
  ⟨f, hf⟩

end AlgAut

/-- Concrete nontriviality witness for `DivisionOctonionReal.AlgAut`: the Cayley--Dickson
conjugation `(i, j, k, ℓ) ↦ (i, j, k, -ℓ)` is an automorphism different from `1`. -/
theorem exists_algAut_ne_one : ∃ f : AlgAut, f ≠ 1 := by
  let u : imaginary ℝ := ⟨⟨⟨0, 1, 0, 0⟩, 0⟩, mem_imaginary_iff_re.mpr rfl⟩
  let v : imaginary ℝ := ⟨⟨⟨0, 0, 1, 0⟩, 0⟩, mem_imaginary_iff_re.mpr rfl⟩
  let ℓ : imaginary ℝ := ⟨⟨0, -1⟩, mem_imaginary_iff_re.mpr rfl⟩
  have hu : ‖u‖ = 1 := by
    rw [← Submodule.norm_coe u, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq_sum]
    norm_num [u]
  have hv : ‖v‖ = 1 := by
    rw [← Submodule.norm_coe v, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq_sum]
    norm_num [v]
  have huv : ⟪u, v⟫_ℝ = 0 := by
    rw [Submodule.coe_inner, inner_def, Quaternion.inner_def, Quaternion.inner_def]
    norm_num [u, v]
  have hℓ : ‖ℓ‖ = 1 := by
    rw [← Submodule.norm_coe ℓ, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq_sum]
    norm_num [ℓ]
  have hℓ_orth : ℓ ∈ (quatSubalgebraImag u v)ᗮ := by
    rw [mem_orthogonal_quatSubalgebraImag_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [Submodule.coe_inner, inner_def, Quaternion.inner_def, Quaternion.inner_def]
      norm_num [u, ℓ]
    · rw [Submodule.coe_inner, inner_def, Quaternion.inner_def, Quaternion.inner_def]
      norm_num [v, ℓ]
    · rw [Submodule.coe_inner, coe_imaginaryCross, cross_apply, inner_def, Quaternion.inner_def,
        Quaternion.inner_def]
      norm_num [u, v, ℓ, invOf_eq_inv]
  let f := cayleyDoublingAut hu hv huv hℓ hℓ_orth
  refine ⟨f, fun hf ↦ ?_⟩
  have hev := congrArg (fun g : AlgAut ↦ (g ⟨0, 1⟩).snd.re) hf
  rw [cayleyDoublingAut_apply_l, AlgAut.one_apply] at hev
  norm_num [ℓ] at hev

end DivisionOctonionReal

end TauCeti
