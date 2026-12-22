module

public import Mathlib.Algebra.Ring.Associator
public import TauCeti.Algebra.Octonion.Basic

import PaperLib.Algebra.Octonion.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.Associator

/-!
# Split Imaginary Cross Product, Associative Three-Form, and Artin's Theorem

Every element `x` of Zorn's split octonion algebra `TauCeti.Octonion R` over a commutative ring `R`
satisfies the quadratic rank-two equation `x * x = trace x • x - norm x • 1`. Polarizing this
identity without characteristic assumptions governs the anticommutator `x * y + y * x` across
arbitrary commutative rings and shows that every `R`-submodule containing `1` is invariant under
octonion conjugation. When `2` is invertible in `R`, half the commutator defines the
seven-dimensional imaginary cross product `cross` and its contraction with the associated bilinear
form of the norm defines the alternating associative three-form `associativeForm R`, obeying the
double-cross-product associator identity and Lagrange's norm identity on `imaginary R`. Returning
to arbitrary commutative rings without invertibility hypotheses, the polarized rank-two equation and
alternativity imply Emil Artin's theorem: any one element generates a commutative associative
subalgebra spanned by `{1, x}`, and any two elements `x, y` generate a conjugation-closed
associative subalgebra spanned by `{1, x, y, x * y}`, whereas three elements fail associativity
over every nontrivial commutative ring.

## Main declarations

- `TauCeti.Octonion.norm_add`, `TauCeti.Octonion.mul_add_mul_comm`,
  `TauCeti.Octonion.mul_self_of_mem_imaginary`,
  `TauCeti.Octonion.mul_add_mul_comm_of_mem_imaginary`,
  `TauCeti.Octonion.conj_mem_of_one_mem`: characteristic-free polarized rank-two identity,
  imaginary square and anticommutator laws, and conjugation invariance of unital submodules.
- `TauCeti.Octonion.cross`, `TauCeti.Octonion.associativeForm`: the commutator cross product
  `x × y = ⅟2 • (x * y - y * x)` and associative `3`-form
  `φ(x, y, z) = β(x × y, z)` when `[Invertible (2 : R)]`, with alternating, cyclic-invariance,
  orthogonality, imaginary-product decomposition (`mul_eq_neg_associated_smul_one_add_cross`,
  `cross_eq_mul_add_associated_smul_one`), associator (`cross_cross_sub_cross_cross`,
  `cross_cross_eq_smul_sub_smul`), and Lagrange (`norm_cross`) identities.
- `TauCeti.Octonion.adjoin_single_toSubmodule_eq_span`,
  `TauCeti.Octonion.mul_comm_of_mem_adjoin_single`,
  `TauCeti.Octonion.adjoin_toSubmodule_eq_span`, `TauCeti.Octonion.conj_mem_adjoin`,
  `TauCeti.Octonion.associator_eq_zero_of_mem_adjoin`,
  `TauCeti.Octonion.mul_assoc_of_mem_adjoin`,
  `TauCeti.Octonion.exists_not_mul_assoc_adjoin_three`: characteristic-free single-generator
  commutativity, Artin's two-generator associativity theorem, and `[Nontrivial R]` three-generator
  nonassociativity witness.
-/

public section

namespace TauCeti.Octonion

open Matrix

/-! ### 1. Characteristic-free polarized rank-two identity and imaginary octonions -/

section PolarizedRankTwo

variable {R : Type*} [CommRing R]

/-- Expansion of `norm (x + y)` in terms of `QuadraticMap.polar (normQuadraticForm R)`. -/
theorem norm_add (x y : Octonion R) :
    norm (x + y) = norm x + norm y + QuadraticMap.polar (normQuadraticForm R) x y := by
  simpa only [normQuadraticForm_apply] using QuadraticMap.map_add (normQuadraticForm R) x y

/-- Expansion of `norm (x - y)` in terms of `QuadraticMap.polar (normQuadraticForm R)`. -/
theorem norm_sub (x y : Octonion R) :
    norm (x - y) = norm x + norm y - QuadraticMap.polar (normQuadraticForm R) x y := by
  rw [sub_eq_add_neg, norm_add, norm_neg, QuadraticMap.polar_neg_right, ← sub_eq_add_neg]

/-- **Polarized rank-two equation**: over any commutative ring `R`, `x * y + y * x` is an
`R`-linear combination of `x`, `y`, and `1` governed by `trace` and the polarized norm form. -/
theorem mul_add_mul_comm (x y : Octonion R) :
    x * y + y * x =
      trace y • x + trace x • y - QuadraticMap.polar (normQuadraticForm R) x y • 1 := by
  have h := mul_self (x + y)
  rw [add_mul, mul_add, mul_add, mul_self x, mul_self y, map_add, norm_add] at h
  simp only [add_smul, smul_add] at h
  linear_combination (norm := module) h

/-- Every imaginary split octonion `x ∈ imaginary R` satisfies `x * x = -norm x • 1`. -/
theorem mul_self_of_mem_imaginary {x : Octonion R} (hx : x ∈ imaginary R) :
    x * x = -norm x • 1 := by
  rw [mul_self, mem_imaginary.mp hx, zero_smul, zero_sub, neg_smul]

/-- **Imaginary anticommutator identity**: for imaginary octonions `x, y ∈ imaginary R` over any
commutative ring `R`, `x * y + y * x = -QuadraticMap.polar (normQuadraticForm R) x y • 1`. -/
theorem mul_add_mul_comm_of_mem_imaginary {x y : Octonion R} (hx : x ∈ imaginary R)
    (hy : y ∈ imaginary R) :
    x * y + y * x = -QuadraticMap.polar (normQuadraticForm R) x y • 1 := by
  rw [mul_add_mul_comm, mem_imaginary.mp hx, mem_imaginary.mp hy, zero_smul, zero_smul, add_zero,
    zero_sub, neg_smul]

/-- Pairing any octonion `x` against an imaginary octonion `y` under the polarized norm form equals
`-trace (x * y)`. -/
theorem polar_normQuadraticForm_of_mem_imaginary_right (x : Octonion R) {y : Octonion R}
    (hy : y ∈ imaginary R) :
    QuadraticMap.polar (normQuadraticForm R) x y = -trace (x * y) := by
  rw [← trace_mul_conj, mem_imaginary_iff_conj_eq_neg.mp hy, mul_neg, map_neg]

/-- Pairing an imaginary octonion `x` against any octonion `y` under the polarized norm form equals
`-trace (x * y)`. -/
theorem polar_normQuadraticForm_of_mem_imaginary_left {x : Octonion R} (hx : x ∈ imaginary R)
    (y : Octonion R) :
    QuadraticMap.polar (normQuadraticForm R) x y = -trace (x * y) := by
  rw [QuadraticMap.polar_comm, polar_normQuadraticForm_of_mem_imaginary_right y hx, trace_mul_comm]

/-- Every `R`-submodule of `Octonion R` containing `1` is closed under octonion conjugation. -/
theorem conj_mem_of_one_mem {M : Submodule R (Octonion R)} (h1 : (1 : Octonion R) ∈ M)
    {x : Octonion R} (hx : x ∈ M) : conj x ∈ M := by
  rw [conj_eq_trace_smul_one_sub]
  exact sub_mem (M.smul_mem (trace x) h1) hx

/-- In any `R`-submodule `M` of `Octonion R` containing `1`, `conj x ∈ M` if and only if `x ∈ M`. -/
theorem conj_mem_iff_of_one_mem {M : Submodule R (Octonion R)} (h1 : (1 : Octonion R) ∈ M)
    {x : Octonion R} : conj x ∈ M ↔ x ∈ M :=
  ⟨fun h ↦ conj_conj x ▸ conj_mem_of_one_mem h1 h, conj_mem_of_one_mem h1⟩

end PolarizedRankTwo

/-! ### 2. Split imaginary cross product and associative three-form -/

section CrossAndAssociativeForm

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- On the diagonal, the associated symmetric bilinear form of `normQuadraticForm R` recovers
`norm x`. -/
@[simp, grind =]
theorem associated_normQuadraticForm_self (x : Octonion R) :
    QuadraticMap.associated (normQuadraticForm R) x x = norm x := by
  rw [QuadraticMap.associated_eq_self_apply, normQuadraticForm_apply]

/-- Symmetry of the associated bilinear form of `normQuadraticForm R`. -/
theorem associated_normQuadraticForm_comm (x y : Octonion R) :
    QuadraticMap.associated (normQuadraticForm R) x y =
      QuadraticMap.associated (normQuadraticForm R) y x :=
  (QuadraticForm.associated_isSymm R (normQuadraticForm R)).eq x y

/-- Twice the associated bilinear form of `normQuadraticForm R` equals its polar form. -/
theorem two_mul_associated_normQuadraticForm (x y : Octonion R) :
    2 * QuadraticMap.associated (normQuadraticForm R) x y =
      QuadraticMap.polar (normQuadraticForm R) x y := by
  rw [associated_normQuadraticForm_apply, trace_mul_conj, mul_invOf_cancel_left']

/-- Pairing an imaginary octonion `u` against `z` under the associated bilinear form equals
`-⅟(2 : R) * trace (u * z)`. -/
theorem associated_normQuadraticForm_of_mem_imaginary_left {u : Octonion R} (hu : u ∈ imaginary R)
    (z : Octonion R) :
    QuadraticMap.associated (normQuadraticForm R) u z = -⅟(2 : R) * trace (u * z) := by
  rw [associated_normQuadraticForm_apply, trace_mul_conj,
    polar_normQuadraticForm_of_mem_imaginary_left hu z]
  ring

/-- **Seven-dimensional commutator cross product** `x × y = ⅟2 • (x * y - y * x)` on `Octonion R`
when `2` is invertible in `R`. -/
def cross : Octonion R →ₗ[R] Octonion R →ₗ[R] Octonion R :=
  ⅟(2 : R) • (LinearMap.mul R (Octonion R) - (LinearMap.mul R (Octonion R)).flip)

/-- Definitional unfolding of `TauCeti.Octonion.cross`. -/
theorem cross_def :
    (cross : Octonion R →ₗ[R] Octonion R →ₗ[R] Octonion R) =
      ⅟(2 : R) • (LinearMap.mul R (Octonion R) - (LinearMap.mul R (Octonion R)).flip) := by rfl

/-- Evaluation formula `cross x y = ⅟(2 : R) • (x * y - y * x)`. -/
@[grind =]
theorem cross_apply (x y : Octonion R) : cross x y = ⅟(2 : R) • (x * y - y * x) := by
  simp [cross_def]

/-- Skew-symmetry of the octonion cross product: `cross y x = -cross x y`. -/
theorem cross_anticomm (x y : Octonion R) : cross y x = -cross x y := by
  rw [cross_apply, cross_apply, ← smul_neg, neg_sub]

/-- Alternating law for the octonion cross product: `cross x x = 0`. -/
@[simp, grind =]
theorem cross_self (x : Octonion R) : cross x x = 0 := by
  rw [cross_apply, sub_self, smul_zero]

/-- Every octonion cross product has vanishing trace. -/
@[grind =]
theorem trace_cross (x y : Octonion R) : trace (cross x y) = 0 := by
  rw [cross_apply, _root_.map_smul, map_sub, trace_mul_comm x y, sub_self, smul_zero]

/-- The two diagonal entries of any octonion cross product sum to zero. -/
@[simp]
theorem add_a_b_cross (x y : Octonion R) : (cross x y).a + (cross x y).b = 0 := by
  rw [← trace_apply, trace_cross]

/-- Every octonion cross product takes values in `imaginary R`. -/
theorem cross_mem_imaginary (x y : Octonion R) : cross x y ∈ imaginary R :=
  mem_imaginary.mpr (trace_cross x y)

/-- Octonion conjugation negates every cross product: `conj (cross x y) = -cross x y`. -/
@[simp, grind =]
theorem conj_cross (x y : Octonion R) : conj (cross x y) = -cross x y :=
  mem_imaginary_iff_conj_eq_neg.mp (cross_mem_imaginary x y)

/-- Crossing with `1` on the left vanishes: `cross 1 x = 0`. -/
@[simp, grind =]
theorem cross_one_left (x : Octonion R) : cross (1 : Octonion R) x = 0 := by
  rw [cross_apply, one_mul, mul_one, sub_self, smul_zero]

/-- Crossing with `1` on the right vanishes: `cross x 1 = 0`. -/
@[simp, grind =]
theorem cross_one_right (x : Octonion R) : cross x (1 : Octonion R) = 0 := by
  rw [cross_apply, mul_one, one_mul, sub_self, smul_zero]

/-- On imaginary octonions `u, v ∈ imaginary R`, the cross product is `u * v` plus its scalar
inner-product part `β(u, v) • 1`. -/
theorem cross_eq_mul_add_associated_smul_one {u v : Octonion R} (hu : u ∈ imaginary R)
    (hv : v ∈ imaginary R) :
    cross u v = u * v + QuadraticMap.associated (normQuadraticForm R) u v • 1 := by
  rw [cross_apply, invOf_smul_eq_iff]
  have h := mul_add_mul_comm_of_mem_imaginary hu hv
  rw [← two_mul_associated_normQuadraticForm] at h
  have hvu : v * u = -(2 * QuadraticMap.associated (normQuadraticForm R) u v) • 1 - u * v :=
    eq_sub_of_add_eq' h
  rw [hvu]
  module

/-- **Imaginary product decomposition**: for `u, v ∈ imaginary R`, the octonion product decomposes
into its scalar part `-β(u, v) • 1` and its imaginary cross product `cross u v`. -/
theorem mul_eq_neg_associated_smul_one_add_cross {u v : Octonion R} (hu : u ∈ imaginary R)
    (hv : v ∈ imaginary R) :
    u * v = -QuadraticMap.associated (normQuadraticForm R) u v • 1 + cross u v := by
  rw [cross_eq_mul_add_associated_smul_one hu hv, neg_smul]
  abel

variable (R) in
/-- **The associative three-form** `φ(x, y, z) = β(cross x y, z)` on `Octonion R` when `2` is
invertible in `R`. -/
def associativeForm : Octonion R →ₗ[R] Octonion R →ₗ[R] Octonion R →ₗ[R] R :=
  cross.compr₂ (QuadraticMap.associated (normQuadraticForm R))

/-- Definitional unfolding of `TauCeti.Octonion.associativeForm`. -/
theorem associativeForm_def :
    associativeForm R = cross.compr₂ (QuadraticMap.associated (normQuadraticForm R)) := by rfl

/-- Evaluation formula `associativeForm R x y z = β(cross x y, z)`. -/
@[grind =]
theorem associativeForm_apply (x y z : Octonion R) :
    associativeForm R x y z = QuadraticMap.associated (normQuadraticForm R) (cross x y) z := by rfl

/-- Skew-symmetry of `associativeForm R` in its first two arguments. -/
theorem associativeForm_swap_left (x y z : Octonion R) :
    associativeForm R y x z = -associativeForm R x y z := by
  rw [associativeForm_apply, associativeForm_apply, cross_anticomm x y, map_neg,
    LinearMap.neg_apply]

/-- **Cyclic invariance of `associativeForm R`**: `φ(y, z, x) = φ(x, y, z)`. -/
theorem associativeForm_cycle (x y z : Octonion R) :
    associativeForm R y z x = associativeForm R x y z := by
  rw [associativeForm_apply, associativeForm_apply,
    associated_normQuadraticForm_of_mem_imaginary_left (cross_mem_imaginary y z) x,
    associated_normQuadraticForm_of_mem_imaginary_left (cross_mem_imaginary x y) z,
    cross_apply, cross_apply, smul_mul_assoc, smul_mul_assoc, sub_mul, sub_mul,
    _root_.map_smul, _root_.map_smul, map_sub, map_sub, smul_eq_mul, smul_eq_mul]
  have h1 : trace (y * z * x) = trace (x * y * z) := by
    rw [trace_mul_cycle x y z, trace_mul_cycle z x y]
  have h2 : trace (z * y * x) = trace (y * x * z) := by
    rw [trace_mul_cycle z y x, trace_mul_cycle x z y]
  rw [h1, h2]

/-- Skew-symmetry of `associativeForm R` in its last two arguments. -/
theorem associativeForm_swap_right (x y z : Octonion R) :
    associativeForm R x z y = -associativeForm R x y z := by
  rw [← associativeForm_cycle, associativeForm_swap_left, ← associativeForm_cycle,
    ← associativeForm_cycle]

/-- Skew-symmetry of `associativeForm R` in its first and third arguments. -/
theorem associativeForm_swap_outer (x y z : Octonion R) :
    associativeForm R z y x = -associativeForm R x y z := by
  rw [← associativeForm_cycle, associativeForm_swap_left]

/-- The associative three-form vanishes when its first two arguments agree. -/
@[simp, grind =]
theorem associativeForm_self_left (x z : Octonion R) : associativeForm R x x z = 0 := by
  rw [associativeForm_apply, cross_self, map_zero, LinearMap.zero_apply]

/-- The associative three-form vanishes when its last two arguments agree. -/
@[simp, grind =]
theorem associativeForm_self_right (x y : Octonion R) : associativeForm R x y y = 0 := by
  rw [← associativeForm_cycle, associativeForm_self_left]

/-- The associative three-form vanishes when its first and third arguments agree. -/
@[simp, grind =]
theorem associativeForm_self_outer (x y : Octonion R) : associativeForm R x y x = 0 := by
  rw [associativeForm_cycle, associativeForm_self_left]

/-- Orthogonality of `cross x y` to its left factor `x` under `β`. -/
@[simp, grind =]
theorem associated_cross_self_left (x y : Octonion R) :
    QuadraticMap.associated (normQuadraticForm R) (cross x y) x = 0 := by
  rw [← associativeForm_apply, associativeForm_self_outer]

/-- Orthogonality of `cross x y` to its right factor `y` under `β`. -/
@[simp, grind =]
theorem associated_cross_self_right (x y : Octonion R) :
    QuadraticMap.associated (normQuadraticForm R) (cross x y) y = 0 := by
  rw [← associativeForm_apply, associativeForm_self_right]

/-! #### Double cross product, associator, and Lagrange identities on `imaginary R` -/

/-- **Double cross-product and associator identity** on `imaginary R`: for `u, v, w ∈ imaginary R`,
`(u × v) × w - u × (v × w) = associator u v w + β(u, v) • w - β(v, w) • u`. -/
theorem cross_cross_sub_cross_cross {u v w : Octonion R} (hu : u ∈ imaginary R)
    (hv : v ∈ imaginary R) (hw : w ∈ imaginary R) :
    cross (cross u v) w - cross u (cross v w) =
      associator u v w + QuadraticMap.associated (normQuadraticForm R) u v • w -
        QuadraticMap.associated (normQuadraticForm R) v w • u := by
  rw [cross_eq_mul_add_associated_smul_one (cross_mem_imaginary u v) hw,
    cross_eq_mul_add_associated_smul_one hu (cross_mem_imaginary v w),
    associated_normQuadraticForm_comm u (cross v w),
    ← associativeForm_apply, ← associativeForm_apply, associativeForm_cycle u v w,
    cross_eq_mul_add_associated_smul_one hu hv, cross_eq_mul_add_associated_smul_one hv hw]
  simp only [associator_apply, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  abel

/-- **Repeated-factor double cross product** on `imaginary R`: for `u, v ∈ imaginary R`,
`u × (u × v) = β(u, v) • u - norm u • v`. -/
theorem cross_cross_eq_smul_sub_smul {u v : Octonion R} (hu : u ∈ imaginary R)
    (hv : v ∈ imaginary R) :
    cross u (cross u v) =
      QuadraticMap.associated (normQuadraticForm R) u v • u - norm u • v := by
  have h := cross_cross_sub_cross_cross hu hu hv
  rw [cross_self, map_zero, LinearMap.zero_apply, associator_self_left, zero_add,
    associated_normQuadraticForm_self] at h
  linear_combination (norm := module) -h

/-- Right repeated-factor double cross product on `imaginary R`: for `u, v ∈ imaginary R`,
`(u × v) × v = β(u, v) • v - norm v • u`. -/
theorem cross_cross_eq_smul_sub_smul_right {u v : Octonion R} (hu : u ∈ imaginary R)
    (hv : v ∈ imaginary R) :
    cross (cross u v) v =
      QuadraticMap.associated (normQuadraticForm R) u v • v - norm v • u := by
  have h := cross_cross_sub_cross_cross hu hv hv
  rw [cross_self, map_zero, sub_zero, associator_self_right, zero_add,
    associated_normQuadraticForm_self] at h
  exact h

/-- **Lagrange norm identity** on `imaginary R`: for `u, v ∈ imaginary R`,
`norm (cross u v) = norm u * norm v - β(u, v) ^ 2`. -/
theorem norm_cross {u v : Octonion R} (hu : u ∈ imaginary R) (hv : v ∈ imaginary R) :
    norm (cross u v) =
      norm u * norm v - QuadraticMap.associated (normQuadraticForm R) u v ^ 2 := by
  rw [← associated_normQuadraticForm_self (cross u v), ← associativeForm_apply,
    associativeForm_cycle, associativeForm_apply, cross_anticomm u (cross u v),
    cross_cross_eq_smul_sub_smul hu hv]
  simp only [map_neg, map_sub, _root_.map_smul, LinearMap.neg_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, associated_normQuadraticForm_self, smul_eq_mul]
  ring

end CrossAndAssociativeForm

section CrossWitnesses

private lemma cross_upperVec_std {R : Type*} [CommRing R] [Invertible (2 : R)] :
    cross (upperVec R ![1, 0, 0]) (upperVec R ![0, 1, 0]) = lowerVec R ![0, 0, 1] := by
  rw [cross_apply, upperVec_mul_upperVec, upperVec_mul_upperVec, ← map_sub, ← _root_.map_smul]
  apply congrArg (lowerVec R)
  funext i
  fin_cases i <;> simp [_root_.cross_apply, one_add_one_eq_two]

variable {R : Type*} [CommRing R] [Invertible (2 : R)] [Nontrivial R]

/-- Over any nontrivial commutative ring `R` with `2` invertible, `cross` is non-identically zero
on `imaginary R`. -/
theorem exists_cross_ne_zero :
    ∃ u ∈ imaginary R, ∃ v ∈ imaginary R, cross u v ≠ 0 := by
  refine ⟨upperVec R ![1, 0, 0], upperVec_mem_imaginary _,
    upperVec R ![0, 1, 0], upperVec_mem_imaginary _, ?_⟩
  rw [cross_upperVec_std, ne_eq, lowerVec_eq_zero]
  intro h0
  have h1 : (1 : R) = 0 := by simpa using congrFun h0 2
  exact one_ne_zero h1

/-- Over any nontrivial commutative ring `R` with `2` invertible, `associativeForm R` is
non-identically zero on `imaginary R`. -/
theorem exists_associativeForm_ne_zero :
    ∃ u ∈ imaginary R, ∃ v ∈ imaginary R, ∃ w ∈ imaginary R, associativeForm R u v w ≠ 0 := by
  refine ⟨upperVec R ![1, 0, 0], upperVec_mem_imaginary _,
    upperVec R ![0, 1, 0], upperVec_mem_imaginary _,
    upperVec R ![0, 0, 1], upperVec_mem_imaginary _, ?_⟩
  rw [associativeForm_apply, cross_upperVec_std, associated_normQuadraticForm_apply,
    trace_mul_conj]
  intro h0
  have hpol : QuadraticMap.polar (normQuadraticForm R) (lowerVec R ![0, 0, 1])
      (upperVec R ![0, 0, 1]) = -1 := by
    rw [QuadraticMap.polar_comm, polar_upperVec_lowerVec]
    simp
  rw [hpol, mul_neg_one, neg_eq_zero] at h0
  have h1 : (1 : R) = 0 := by rw [← mul_invOf_self (2 : R), h0, mul_zero]
  exact one_ne_zero h1

end CrossWitnesses

/-! ### 3. Artin's theorem for Zorn's split octonions (characteristic-free) -/

section Artin

variable {R : Type*} [CommRing R]

private lemma mem_span_two_of_eq {x z : Octonion R} (a b : R) (h : z = a • 1 + b • x) :
    z ∈ Submodule.span R ({1, x} : Set (Octonion R)) := by
  subst h
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private lemma mul_mem_span_single (x : Octonion R) {a b : Octonion R}
    (ha : a ∈ Submodule.span R ({1, x} : Set (Octonion R)))
    (hb : b ∈ Submodule.span R ({1, x} : Set (Octonion R))) :
    a * b ∈ Submodule.span R ({1, x} : Set (Octonion R)) := by
  have key : ∀ u ∈ ({1, x} : Set (Octonion R)), ∀ v ∈ ({1, x} : Set (Octonion R)),
      u * v ∈ Submodule.span R ({1, x} : Set (Octonion R)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, one_mul,
      mul_one]
    refine ⟨⟨Submodule.subset_span (by simp), Submodule.subset_span (by simp)⟩,
      ⟨Submodule.subset_span (by simp), ?_⟩⟩
    exact mem_span_two_of_eq (-norm x) (trace x) (by rw [mul_self]; module)
  have hle : Submodule.map₂ (LinearMap.mul R (Octonion R))
      (Submodule.span R ({1, x} : Set (Octonion R)))
      (Submodule.span R ({1, x} : Set (Octonion R))) ≤
      Submodule.span R ({1, x} : Set (Octonion R)) := by
    rw [Submodule.map₂_span_span, Submodule.span_le]
    exact Set.image2_subset_iff.mpr key
  exact hle (Submodule.apply_mem_map₂ _ ha hb)

/-- **Single-generator subalgebra span**: over any commutative ring `R`, the subalgebra generated
by `1` and `x` in `Octonion R` equals the `R`-linear span of `{1, x}`. -/
theorem adjoin_single_toSubmodule_eq_span (x : Octonion R) :
    (NonUnitalAlgebra.adjoin R ({1, x} : Set (Octonion R))).toSubmodule =
      Submodule.span R {1, x} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · have hle := NonUnitalAlgebra.adjoin_le
      (S := (Submodule.span R ({1, x} : Set (Octonion R))).toNonUnitalSubalgebra
        fun _ _ ↦ mul_mem_span_single x)
      (s := {1, x}) fun a ha ↦ Submodule.subset_span ha
    exact fun a ha ↦ hle ha
  · simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe,
      NonUnitalSubalgebra.mem_toSubmodule]
    exact ⟨NonUnitalAlgebra.subset_adjoin R (by simp), NonUnitalAlgebra.subset_adjoin R (by simp)⟩

/-- Any two elements of the single-generator subalgebra `NonUnitalAlgebra.adjoin R {1, x}` commute.
-/
theorem mul_comm_of_mem_adjoin_single {x a b : Octonion R}
    (ha : a ∈ NonUnitalAlgebra.adjoin R ({1, x} : Set (Octonion R)))
    (hb : b ∈ NonUnitalAlgebra.adjoin R ({1, x} : Set (Octonion R))) :
    a * b = b * a := by
  rw [← NonUnitalSubalgebra.mem_toSubmodule, adjoin_single_toSubmodule_eq_span] at ha hb
  induction ha using Submodule.span_induction generalizing b with
  | mem u hu =>
    induction hb using Submodule.span_induction with
    | mem v hv =>
      rcases Set.mem_insert_iff.mp hu with rfl | rfl <;>
        rcases Set.mem_insert_iff.mp hv with rfl | hvx
      · rfl
      · rw [Set.mem_singleton_iff.mp hvx, one_mul, mul_one]
      · rw [mul_one, one_mul]
      · rw [Set.mem_singleton_iff.mp hvx]
    | zero => rw [mul_zero, zero_mul]
    | add v₁ v₂ _ _ ih₁ ih₂ => rw [mul_add, add_mul, ih₁, ih₂]
    | smul r v _ ih => rw [mul_smul_comm, smul_mul_assoc, ih]
  | zero => rw [zero_mul, mul_zero]
  | add u₁ u₂ _ _ ih₁ ih₂ => rw [add_mul, mul_add, ih₁ hb, ih₂ hb]
  | smul r u _ ih => rw [smul_mul_assoc, mul_smul_comm, ih hb]

private lemma mem_span_four_of_eq {x y z : Octonion R} (a b c d : R)
    (h : z = a • 1 + b • x + c • y + d • (x * y)) :
    z ∈ Submodule.span R ({1, x, y, x * y} : Set (Octonion R)) := by
  subst h
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;>
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

private lemma mul_mem_span_two (x y : Octonion R) {a b : Octonion R}
    (ha : a ∈ Submodule.span R ({1, x, y, x * y} : Set (Octonion R)))
    (hb : b ∈ Submodule.span R ({1, x, y, x * y} : Set (Octonion R))) :
    a * b ∈ Submodule.span R ({1, x, y, x * y} : Set (Octonion R)) := by
  have key : ∀ u ∈ ({1, x, y, x * y} : Set (Octonion R)),
      ∀ v ∈ ({1, x, y, x * y} : Set (Octonion R)),
        u * v ∈ Submodule.span R ({1, x, y, x * y} : Set (Octonion R)) := by
    let p := -QuadraticMap.polar (normQuadraticForm R) x y
    have hyx : y * x = trace y • x + trace x • y + p • 1 - x * y := by
      have h := mul_add_mul_comm x y
      dsimp only [p]
      rw [neg_smul, ← sub_eq_add_neg]
      exact eq_sub_of_add_eq' h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, one_mul,
      mul_one]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
    all_goals try (apply Submodule.subset_span; simp; done)
    · exact mem_span_four_of_eq (-norm x) (trace x) 0 0 (by rw [mul_self]; module)
    · refine mem_span_four_of_eq 0 0 (-norm x) (trace x) ?_
      rw [← left_alternative, mul_self]
      simp only [sub_mul, smul_mul_assoc, one_mul]
      module
    · exact mem_span_four_of_eq p (trace y) (trace x) (-1) (by rw [hyx]; module)
    · exact mem_span_four_of_eq (-norm y) 0 (trace y) 0 (by rw [mul_self]; module)
    · refine mem_span_four_of_eq (-(trace x * norm y)) (norm y) (trace x * trace y + p) 0 ?_
      rw [← flexible, hyx]
      simp only [add_mul, sub_mul, smul_mul_assoc, one_mul, right_alternative, mul_self y, mul_sub,
        mul_smul_comm, mul_one]
      module
    · refine mem_span_four_of_eq (-(trace y * norm x)) (trace x * trace y + p) (norm x) 0 ?_
      rw [flexible, hyx]
      simp only [mul_add, mul_sub, mul_smul_comm, mul_one, ← left_alternative, mul_self x, sub_mul,
        smul_mul_assoc, one_mul]
      module
    · refine mem_span_four_of_eq 0 (-norm y) 0 (trace y) ?_
      rw [right_alternative, mul_self y]
      simp only [mul_sub, mul_smul_comm, mul_one]
      module
    · exact mem_span_four_of_eq (-norm (x * y)) 0 0 (trace (x * y)) (by rw [mul_self]; module)
  have hle : Submodule.map₂ (LinearMap.mul R (Octonion R))
      (Submodule.span R ({1, x, y, x * y} : Set (Octonion R)))
      (Submodule.span R ({1, x, y, x * y} : Set (Octonion R))) ≤
      Submodule.span R ({1, x, y, x * y} : Set (Octonion R)) := by
    rw [Submodule.map₂_span_span, Submodule.span_le]
    exact Set.image2_subset_iff.mpr key
  exact hle (Submodule.apply_mem_map₂ _ ha hb)

/-- **Two-generator subalgebra span**: over any commutative ring `R`, the subalgebra of
`Octonion R` generated by `1`, `x`, and `y` equals the `R`-linear span of `{1, x, y, x * y}`. -/
theorem adjoin_toSubmodule_eq_span (x y : Octonion R) :
    (NonUnitalAlgebra.adjoin R ({1, x, y} : Set (Octonion R))).toSubmodule =
      Submodule.span R {1, x, y, x * y} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · have hle := NonUnitalAlgebra.adjoin_le
      (S := (Submodule.span R ({1, x, y, x * y} : Set (Octonion R))).toNonUnitalSubalgebra
        fun _ _ ↦ mul_mem_span_two x y)
      (s := {1, x, y}) fun a ha ↦ Submodule.subset_span (by aesop)
    exact fun a ha ↦ hle ha
  · have hx : x ∈ NonUnitalAlgebra.adjoin R ({1, x, y} : Set (Octonion R)) :=
      NonUnitalAlgebra.subset_adjoin R (by simp)
    have hy : y ∈ NonUnitalAlgebra.adjoin R ({1, x, y} : Set (Octonion R)) :=
      NonUnitalAlgebra.subset_adjoin R (by simp)
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe,
      NonUnitalSubalgebra.mem_toSubmodule]
    exact ⟨NonUnitalAlgebra.subset_adjoin R (by simp), hx, hy, mul_mem hx hy⟩

/-- The two-generator subalgebra `NonUnitalAlgebra.adjoin R {1, x, y}` is closed under octonion
conjugation. -/
theorem conj_mem_adjoin {x y a : Octonion R}
    (ha : a ∈ NonUnitalAlgebra.adjoin R ({1, x, y} : Set (Octonion R))) :
    conj a ∈ NonUnitalAlgebra.adjoin R ({1, x, y} : Set (Octonion R)) :=
  conj_mem_of_one_mem (NonUnitalAlgebra.subset_adjoin R (by simp)) ha

/-- **Associator vanishing on two-generator subalgebras**: over any commutative ring `R`, the
associator vanishes identically on `NonUnitalAlgebra.adjoin R {1, x, y}`. -/
theorem associator_eq_zero_of_mem_adjoin {x y a b c : Octonion R}
    (ha : a ∈ NonUnitalAlgebra.adjoin R ({1, x, y} : Set (Octonion R)))
    (hb : b ∈ NonUnitalAlgebra.adjoin R ({1, x, y} : Set (Octonion R)))
    (hc : c ∈ NonUnitalAlgebra.adjoin R ({1, x, y} : Set (Octonion R))) :
    associator a b c = 0 := by
  rw [← NonUnitalSubalgebra.mem_toSubmodule, adjoin_toSubmodule_eq_span] at ha hb hc
  refine TauCeti.associator_eq_zero_of_mem_span ?_ ha hb hc
  have h₁ : associator x (x * y) y = 0 := by
    rw [associator_apply, ← left_alternative x y, right_alternative (x * x) y,
      right_alternative x y, left_alternative x (y * y), sub_self]
  have h₂ : associator (x * y) x y = 0 := by rw [associator_swap_left, h₁, neg_zero]
  have h₃ : associator x y (x * y) = 0 := by rw [associator_swap_right, h₁, neg_zero]
  have h₄ : associator y x (x * y) = 0 := by rw [associator_swap_left, h₃, neg_zero]
  have h₅ : associator (x * y) y x = 0 := by rw [associator_swap_right, h₂, neg_zero]
  have h₆ : associator y (x * y) x = 0 := by rw [associator_swap_right, h₄, neg_zero]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  simp only [TauCeti.associator_one_left, TauCeti.associator_one_middle,
    TauCeti.associator_one_right, associator_self_left, associator_self_right,
    associator_self_outer, h₁, h₂, h₃, h₄, h₅, h₆, and_self]

/-- **Artin's theorem for Zorn's split octonions**: over an arbitrary commutative ring `R` (with no
characteristic or invertibility hypotheses), the subalgebra generated by `1`, `x`, and `y` is
associative. -/
theorem mul_assoc_of_mem_adjoin {x y a b c : Octonion R}
    (ha : a ∈ NonUnitalAlgebra.adjoin R ({1, x, y} : Set (Octonion R)))
    (hb : b ∈ NonUnitalAlgebra.adjoin R ({1, x, y} : Set (Octonion R)))
    (hc : c ∈ NonUnitalAlgebra.adjoin R ({1, x, y} : Set (Octonion R))) :
    a * b * c = a * (b * c) :=
  sub_eq_zero.mp (associator_eq_zero_of_mem_adjoin ha hb hc)

/-- Associativity of the single-generator subalgebra `NonUnitalAlgebra.adjoin R {1, x}`. -/
theorem mul_assoc_of_mem_adjoin_single {x a b c : Octonion R}
    (ha : a ∈ NonUnitalAlgebra.adjoin R ({1, x} : Set (Octonion R)))
    (hb : b ∈ NonUnitalAlgebra.adjoin R ({1, x} : Set (Octonion R)))
    (hc : c ∈ NonUnitalAlgebra.adjoin R ({1, x} : Set (Octonion R))) :
    a * b * c = a * (b * c) := by
  have hsub : ({1, x} : Set (Octonion R)) = {1, x, x} := by ext; simp
  rw [hsub] at ha hb hc
  exact mul_assoc_of_mem_adjoin ha hb hc

end Artin

section ArtinSharpness

variable {R : Type*} [CommRing R] [Nontrivial R]

/-- **Sharpness of Artin's theorem**: over every nontrivial commutative ring `R`, there exist three
elements `x, y, z : Octonion R` whose generated subalgebra is not associative. -/
theorem exists_not_mul_assoc_adjoin_three :
    ∃ x y z : Octonion R,
      ∃ a ∈ NonUnitalAlgebra.adjoin R ({1, x, y, z} : Set (Octonion R)),
      ∃ b ∈ NonUnitalAlgebra.adjoin R ({1, x, y, z} : Set (Octonion R)),
      ∃ c ∈ NonUnitalAlgebra.adjoin R ({1, x, y, z} : Set (Octonion R)),
        a * b * c ≠ a * (b * c) := by
  let x : Octonion R := upperVec R ![1, 0, 0]
  let y : Octonion R := lowerVec R ![1, 0, 0]
  let z : Octonion R := upperVec R ![0, 1, 0]
  refine ⟨x, y, z,
    x, NonUnitalAlgebra.subset_adjoin R (by simp),
    y, NonUnitalAlgebra.subset_adjoin R (by simp),
    z, NonUnitalAlgebra.subset_adjoin R (by simp), ?_⟩
  have hxy : x * y = diagIdempotentOne R := by
    simp [x, y]
  have hyz : y * z = 0 := by
    simp [y, z]
  rw [hxy, diagIdempotentOne_mul_upperVec, hyz, mul_zero, ne_eq, upperVec_eq_zero]
  intro h0
  have h1 : (1 : R) = 0 := by simpa using congrFun h0 1
  exact one_ne_zero h1

end ArtinSharpness

end TauCeti.Octonion

end
