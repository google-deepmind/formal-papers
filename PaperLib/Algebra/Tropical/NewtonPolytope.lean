module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Multivariate Newton Polytopes and Polyhedral Homotopy Continuation

This module develops the convex-geometric and algebraic theory of multivariate Newton polytopes,
decoupled univariate Bézout root systems, total-degree homotopy continuation, and Huber–Sturmfels
polyhedral homotopy families:

1. **Real Exponent Casts, Exponent Supports, and Multivariate Newton Polytopes**:
   `MvPolynomial.exponentCast` embeds monomial exponent vectors `ι →₀ ℕ` coordinatewise into
   `ι → ℝ` (`MvPolynomial.exponentCastAddMonoidHom`), inducing the finite real exponent support
   `MvPolynomial.exponentSupport f` and the compact convex Newton polytope
   `MvPolynomial.newtonPolytope f = convexHull ℝ f.exponentSupport` over any commutative semiring.
   We establish coordinate nonnegativity and partial/total-degree bounds, monomial-translation
   covariance, submultiplicativity `(f * g).newtonPolytope ⊆ f.newtonPolytope + g.newtonPolytope`
   over commutative semirings, and **exact Minkowski additivity**
   `(f * g).newtonPolytope = f.newtonPolytope + g.newtonPolytope` (together with finite-product and
   power laws) over any zero-divisor-free commutative semiring (`[NoZeroDivisors R]`,
   hence in particular any integral domain) for arbitrary variable index types `ι` via the
   Krein–Milman theorem on locally convex product spaces `ι → ℝ`.
2. **Decoupled Univariate Zero Loci and the Bézout Dichotomy**:
   `Polynomial.decoupledZeroLocus p = {x : Fin n → R | ∀ i, (p i).eval (x i) = 0}` factors as a
   product of coordinate root sets. Over an integral domain `R`, whenever all `p i ≠ 0`,
   `Polynomial.decoupledZeroLocus p` is finite of cardinality `.ncard ≤ ∏ i, (p i).natDegree`;
   when `R` is an infinite integral domain, every tuple `p` satisfies the Bézout dichotomy
   `(decoupledZeroLocus p).Infinite ∨ (decoupledZeroLocus p).ncard ≤ ∏ i, (p i).natDegree`.
3. **Total-Degree Homotopy Continuation and Start-System Roots of Unity**:
   `MvPolynomial.totalDegreeHomotopy f t i = C (1 - t) * f i + C t * (X i ^ (f i).totalDegree - 1)`
   interpolates between the target system `f` at `t = 0` and the decoupled binomial start system at
   `t = 1`, whose common zero locus coincides with `MvPolynomial.startRootSet R d`. Whenever
   `∀ i, 0 < d i`, `MvPolynomial.startRootSetEquivRootsOfUnity` constructs an explicit equivalence
   `startRootSet R d ≃ ∀ i, rootsOfUnity (d i) R`, yielding exact cardinality `∏ i, d i` over `ℂ`
   and exact start-root count `∏ i, (f i).totalDegree` at `t = 1`.
4. **Huber–Sturmfels Polyhedral Homotopy Families and Witnesses**:
   `MvPolynomial.polyhedralHomotopy f ω t = ∑ u ∈ f.support, monomial u (f.coeff u * t ^ ω u)`
   satisfies `(polyhedralHomotopy f ω t).newtonPolytope ⊆ f.newtonPolytope`, specializes at `t = 1`
   to `f`, composes additively in the lifting weight `ω`, and preserves both `.support` and
   `.newtonPolytope` whenever `t ≠ 0` over a zero-divisor-free commutative semiring, complemented
   by nontrivial witnesses over `ℤ[X₀, X₁]` and `ℤ[X]`.

## Main declarations

* `MvPolynomial.exponentCast`, `MvPolynomial.exponentCastAddMonoidHom`,
  `MvPolynomial.exponentSupport`, `MvPolynomial.newtonPolytope`
* `MvPolynomial.convex_newtonPolytope`, `MvPolynomial.isCompact_newtonPolytope`,
  `MvPolynomial.newtonPolytope_mul_subset`, `MvPolynomial.newtonPolytope_mul`,
  `MvPolynomial.newtonPolytope_prod`, `MvPolynomial.newtonPolytope_pow`
* `Polynomial.decoupledZeroLocus`, `Polynomial.finite_decoupledZeroLocus`,
  `Polynomial.ncard_decoupledZeroLocus_le`,
  `Polynomial.infinite_or_ncard_decoupledZeroLocus_le`
* `MvPolynomial.totalDegreeHomotopy`, `MvPolynomial.startRootSet`,
  `MvPolynomial.startRootSetEquivRootsOfUnity`, `MvPolynomial.ncard_startRootSet_complex`,
  `MvPolynomial.ncard_zeroLocus_totalDegreeHomotopy_one_complex`
* `MvPolynomial.polyhedralHomotopy`, `MvPolynomial.polyhedralHomotopy_one`,
  `MvPolynomial.newtonPolytope_polyhedralHomotopy_subset`,
  `MvPolynomial.support_polyhedralHomotopy_of_ne_zero`,
  `MvPolynomial.newtonPolytope_polyhedralHomotopy_of_ne_zero`
* `MvPolynomial.exists_newtonPolytope_nonempty_int`,
  `MvPolynomial.exists_newtonPolytope_empty_int`,
  `Polynomial.exists_decoupledZeroLocus_ncard_eq_four_int`,
  `Polynomial.exists_decoupledZeroLocus_infinite_int`

## References

* Neil J. Y. Fan, Yao Li, *On the Ehrhart Polynomial of Schubert Matroids*, arXiv:2110.11549
  (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped Pointwise Polynomial

/-! ### Real exponent casts, exponent supports, and multivariate Newton polytopes -/

namespace MvPolynomial

section ExponentCast

variable {ι : Type*}

/-- Coordinatewise cast sending a finitely supported monomial exponent vector `u : ι →₀ ℕ` to its
real coordinate vector `fun i ↦ (u i : ℝ)` in `ι → ℝ`. -/
def exponentCast (u : ι →₀ ℕ) : ι → ℝ := fun i ↦ (u i : ℝ)

/-- Explicit defining formula for `MvPolynomial.exponentCast`. -/
theorem exponentCast_def (u : ι →₀ ℕ) : exponentCast u = fun i ↦ (u i : ℝ) := rfl

/-- Coordinate evaluation formula for `MvPolynomial.exponentCast`. -/
@[simp, grind =] theorem exponentCast_apply (u : ι →₀ ℕ) (i : ι) :
    exponentCast u i = (u i : ℝ) := rfl

/-- `MvPolynomial.exponentCast` sends the zero exponent vector to `0`. -/
@[simp, grind =] theorem exponentCast_zero : exponentCast (0 : ι →₀ ℕ) = 0 := by
  ext i; simp

/-- `MvPolynomial.exponentCast` is additive in the exponent vector. -/
@[simp, grind =] theorem exponentCast_add (u v : ι →₀ ℕ) :
    exponentCast (u + v) = exponentCast u + exponentCast v := by
  ext i; simp

/-- `MvPolynomial.exponentCast` preserves natural scalar multiplication. -/
@[simp, grind =] theorem exponentCast_nsmul (k : ℕ) (u : ι →₀ ℕ) :
    exponentCast (k • u) = k • exponentCast u := by
  ext i; simp

variable (ι) in
/-- `MvPolynomial.exponentCast` bundled as an additive monoid homomorphism `(ι →₀ ℕ) →+ (ι → ℝ)`. -/
def exponentCastAddMonoidHom : (ι →₀ ℕ) →+ (ι → ℝ) where
  toFun := exponentCast
  map_zero' := exponentCast_zero
  map_add' := exponentCast_add

/-- Evaluation formula for `MvPolynomial.exponentCastAddMonoidHom`. -/
@[simp, grind =] theorem exponentCastAddMonoidHom_apply (u : ι →₀ ℕ) :
    exponentCastAddMonoidHom ι u = exponentCast u := rfl

/-- `MvPolynomial.exponentCast` commutes with finite sums. -/
theorem exponentCast_sum {α : Type*} (s : Finset α) (g : α → (ι →₀ ℕ)) :
    exponentCast (∑ a ∈ s, g a) = ∑ a ∈ s, exponentCast (g a) :=
  map_sum (exponentCastAddMonoidHom ι) g s

/-- Every coordinate of `MvPolynomial.exponentCast u` is nonnegative. -/
theorem exponentCast_nonneg (u : ι →₀ ℕ) (i : ι) : 0 ≤ exponentCast u i := Nat.cast_nonneg (u i)

/-- The coordinatewise cast `MvPolynomial.exponentCast` is injective. -/
theorem exponentCast_injective : Function.Injective (@exponentCast ι) := by
  intro u v huv
  ext i
  exact Nat.cast_injective (congrFun huv i)

/-- `MvPolynomial.exponentCast` is injective as an equality equivalence. -/
@[simp, grind =] theorem exponentCast_inj {u v : ι →₀ ℕ} :
    exponentCast u = exponentCast v ↔ u = v := exponentCast_injective.eq_iff

/-- `MvPolynomial.exponentCast u` vanishes if and only if `u = 0`. -/
@[simp] theorem exponentCast_eq_zero_iff {u : ι →₀ ℕ} : exponentCast u = 0 ↔ u = 0 := by
  rw [← exponentCast_zero, exponentCast_inj]

/-- `MvPolynomial.exponentCast` maps `Finsupp.single i k` to `Pi.single i (k : ℝ)`. -/
theorem exponentCast_single [DecidableEq ι] (i : ι) (k : ℕ) :
    exponentCast (Finsupp.single i k) = Pi.single i (k : ℝ) := by
  ext j
  simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

end ExponentCast

section SemiringPolytope

variable {ι R S : Type*} [CommSemiring R] [CommSemiring S]

/-- The real exponent support `E(f) ⊆ ℝ^ι` of a multivariate polynomial `f : MvPolynomial ι R`,
defined as the image of `f.support` under `MvPolynomial.exponentCast`. -/
def exponentSupport (f : MvPolynomial ι R) : Set (ι → ℝ) :=
  exponentCast '' (f.support : Set (ι →₀ ℕ))

/-- Explicit defining formula for `MvPolynomial.exponentSupport`. -/
theorem exponentSupport_def (f : MvPolynomial ι R) :
    f.exponentSupport = exponentCast '' (f.support : Set (ι →₀ ℕ)) := rfl

/-- Membership characterization for `MvPolynomial.exponentSupport`. -/
theorem mem_exponentSupport_iff {f : MvPolynomial ι R} {x : ι → ℝ} :
    x ∈ f.exponentSupport ↔ ∃ u ∈ f.support, exponentCast u = x := by
  simp [exponentSupport]

/-- `exponentCast u` lies in `f.exponentSupport` if and only if `u ∈ f.support`. -/
@[simp, grind =] theorem exponentCast_mem_exponentSupport_iff {f : MvPolynomial ι R} {u : ι →₀ ℕ} :
    exponentCast u ∈ f.exponentSupport ↔ u ∈ f.support := by
  simp [exponentSupport]

/-- The real exponent support of any multivariate polynomial is finite. -/
theorem finite_exponentSupport (f : MvPolynomial ι R) :
    f.exponentSupport.Finite := f.support.finite_toSet.image exponentCast

/-- The zero polynomial has empty real exponent support. -/
@[simp, grind =] theorem exponentSupport_zero : (0 : MvPolynomial ι R).exponentSupport = ∅ := by
  simp [exponentSupport]

/-- The real exponent support of `f` is empty if and only if `f = 0`. -/
@[simp, grind =] theorem exponentSupport_eq_empty_iff {f : MvPolynomial ι R} :
    f.exponentSupport = ∅ ↔ f = 0 := by
  simp [exponentSupport]

/-- The real exponent support of `f` is nonempty if and only if `f ≠ 0`. -/
@[simp] theorem exponentSupport_nonempty_iff {f : MvPolynomial ι R} :
    f.exponentSupport.Nonempty ↔ f ≠ 0 := by
  rw [← Set.ne_empty_iff_nonempty, ne_eq, exponentSupport_eq_empty_iff]

/-- Monotonicity of `MvPolynomial.exponentSupport` with respect to `.support` inclusion. -/
theorem exponentSupport_mono_of_support_subset {f : MvPolynomial ι R} {g : MvPolynomial ι S}
    (h : f.support ⊆ g.support) :
    f.exponentSupport ⊆ g.exponentSupport := Set.image_mono (Finset.coe_subset.mpr h)

/-- Equality of `.support` implies equality of `MvPolynomial.exponentSupport`. -/
theorem exponentSupport_eq_of_support_eq {f : MvPolynomial ι R} {g : MvPolynomial ι S}
    (h : f.support = g.support) :
    f.exponentSupport = g.exponentSupport := by
  simp [exponentSupport, h]

/-- Real exponent support of a nonzero monomial `monomial u c`. -/
theorem exponentSupport_monomial_of_ne_zero (u : ι →₀ ℕ) {c : R} (hc : c ≠ 0) :
    (monomial u c : MvPolynomial ι R).exponentSupport = {exponentCast u} := by
  classical
  rw [exponentSupport, support_monomial, ite_eq_right hc]
  simp

/-- Real exponent support of a constant polynomial `C c` when `c ≠ 0`. -/
theorem exponentSupport_C_of_ne_zero {c : R} (hc : c ≠ 0) :
    (C c : MvPolynomial ι R).exponentSupport = {0} := by
  rw [← monomial_zero', exponentSupport_monomial_of_ne_zero 0 hc, exponentCast_zero]

/-- Real exponent support of `1` over a nontrivial commutative semiring is `{0}`. -/
@[simp] theorem exponentSupport_one [Nontrivial R] :
    (1 : MvPolynomial ι R).exponentSupport = {0} := exponentSupport_C_of_ne_zero one_ne_zero

/-- Real exponent support of a generator `X i` over a nontrivial commutative semiring. -/
theorem exponentSupport_X [Nontrivial R] (i : ι) :
    (X i : MvPolynomial ι R).exponentSupport = {exponentCast (Finsupp.single i 1)} := by
  rw [X, exponentSupport_monomial_of_ne_zero _ one_ne_zero]

/-- Subadditivity of `MvPolynomial.exponentSupport` under polynomial addition. -/
theorem exponentSupport_add_subset (f g : MvPolynomial ι R) :
    (f + g).exponentSupport ⊆ f.exponentSupport ∪ g.exponentSupport := by
  classical
  rintro x ⟨u, hu, rfl⟩
  rcases Finset.mem_union.mp (support_add hu) with huf | hug
  · exact Or.inl (exponentCast_mem_exponentSupport_iff.mpr huf)
  · exact Or.inr (exponentCast_mem_exponentSupport_iff.mpr hug)

/-- Pointwise Minkowski containment of `MvPolynomial.exponentSupport` under multiplication. -/
theorem exponentSupport_mul_subset (f g : MvPolynomial ι R) :
    (f * g).exponentSupport ⊆ f.exponentSupport + g.exponentSupport := by
  classical
  rintro x ⟨w, hw, rfl⟩
  obtain ⟨u, v, huv_eq, huf, hvg⟩ :
      ∃ u v, u + v = w ∧ u ∈ f.support ∧ v ∈ g.support := by
    by_contra! hno
    have hcoeff : (f * g).coeff w = 0 := by
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun uv huv ↦ ?_
      have huv_sum : uv.1 + uv.2 = w := Finset.mem_antidiagonal.mp huv
      by_cases h1 : uv.1 ∈ f.support
      · rw [notMem_support_iff.mp (hno uv.1 uv.2 huv_sum h1), mul_zero]
      · rw [notMem_support_iff.mp h1, zero_mul]
    exact mem_support_iff.mp hw hcoeff
  rw [← huv_eq, exponentCast_add]
  exact Set.add_mem_add (exponentCast_mem_exponentSupport_iff.mpr huf)
    (exponentCast_mem_exponentSupport_iff.mpr hvg)

/-- Scalar multiplication by `C c` shrinks `MvPolynomial.exponentSupport`. -/
theorem exponentSupport_C_mul_subset (c : R) (f : MvPolynomial ι R) :
    (C c * f).exponentSupport ⊆ f.exponentSupport := by
  rintro x ⟨u, hu, rfl⟩
  rw [exponentCast_mem_exponentSupport_iff, mem_support_iff]
  have hne := mem_support_iff.mp hu
  rw [coeff_C_mul] at hne
  exact right_ne_zero_of_mul hne

/-- Coefficient ring maps shrink `MvPolynomial.exponentSupport`. -/
theorem exponentSupport_map_subset (φ : R →+* S) (f : MvPolynomial ι R) :
    (f.map φ).exponentSupport ⊆ f.exponentSupport :=
  exponentSupport_mono_of_support_subset (support_map_subset φ f)

/-- The *Newton polytope* `Newt(f) ⊆ ℝ^ι` of a multivariate polynomial `f : MvPolynomial ι R`,
defined as the real convex hull `convexHull ℝ f.exponentSupport`. -/
def newtonPolytope (f : MvPolynomial ι R) : Set (ι → ℝ) := convexHull ℝ f.exponentSupport

/-- Explicit defining formula for `MvPolynomial.newtonPolytope`. -/
theorem newtonPolytope_def (f : MvPolynomial ι R) :
    f.newtonPolytope = convexHull ℝ f.exponentSupport := rfl

/-- Every point of `MvPolynomial.exponentSupport f` belongs to `MvPolynomial.newtonPolytope f`. -/
theorem subset_newtonPolytope (f : MvPolynomial ι R) :
    f.exponentSupport ⊆ f.newtonPolytope := subset_convexHull ℝ f.exponentSupport

/-- For every `u ∈ f.support`, `exponentCast u` belongs to `MvPolynomial.newtonPolytope f`. -/
theorem exponentCast_mem_newtonPolytope {f : MvPolynomial ι R} {u : ι →₀ ℕ} (hu : u ∈ f.support) :
    exponentCast u ∈ f.newtonPolytope :=
  f.subset_newtonPolytope (exponentCast_mem_exponentSupport_iff.mpr hu)

/-- The Newton polytope `f.newtonPolytope` is convex over `ℝ`. -/
theorem convex_newtonPolytope (f : MvPolynomial ι R) :
    Convex ℝ f.newtonPolytope := convex_convexHull ℝ f.exponentSupport

/-- The Newton polytope `f.newtonPolytope` is compact in the product topology on `ι → ℝ`. -/
theorem isCompact_newtonPolytope (f : MvPolynomial ι R) :
    IsCompact f.newtonPolytope := f.finite_exponentSupport.isCompact_convexHull ℝ

/-- The Newton polytope `f.newtonPolytope` is closed in the product topology on `ι → ℝ`. -/
theorem isClosed_newtonPolytope (f : MvPolynomial ι R) :
    IsClosed f.newtonPolytope := f.isCompact_newtonPolytope.isClosed

/-- The zero polynomial has empty Newton polytope. -/
@[simp, grind =] theorem newtonPolytope_zero : (0 : MvPolynomial ι R).newtonPolytope = ∅ := by
  simp [newtonPolytope]

/-- The Newton polytope of `f` is empty if and only if `f = 0`. -/
@[simp, grind =] theorem newtonPolytope_eq_empty_iff {f : MvPolynomial ι R} :
    f.newtonPolytope = ∅ ↔ f = 0 := by
  rw [newtonPolytope, convexHull_eq_empty, exponentSupport_eq_empty_iff]

/-- The Newton polytope of `f` is nonempty if and only if `f ≠ 0`. -/
@[simp] theorem newtonPolytope_nonempty_iff {f : MvPolynomial ι R} :
    f.newtonPolytope.Nonempty ↔ f ≠ 0 := by
  rw [newtonPolytope, convexHull_nonempty_iff, exponentSupport_nonempty_iff]

/-- Monotonicity of `MvPolynomial.newtonPolytope` with respect to `.support` inclusion. -/
theorem newtonPolytope_mono_of_support_subset {f : MvPolynomial ι R} {g : MvPolynomial ι S}
    (h : f.support ⊆ g.support) :
    f.newtonPolytope ⊆ g.newtonPolytope :=
  convexHull_mono (exponentSupport_mono_of_support_subset h)

/-- Two polynomials with identical `.support` have identical Newton polytopes. -/
theorem newtonPolytope_eq_of_support_eq {f : MvPolynomial ι R} {g : MvPolynomial ι S}
    (h : f.support = g.support) :
    f.newtonPolytope = g.newtonPolytope := by
  rw [newtonPolytope, newtonPolytope, exponentSupport_eq_of_support_eq h]

/-- Newton polytope of a nonzero monomial `monomial u c`. -/
theorem newtonPolytope_monomial_of_ne_zero (u : ι →₀ ℕ) {c : R} (hc : c ≠ 0) :
    (monomial u c : MvPolynomial ι R).newtonPolytope = {exponentCast u} := by
  rw [newtonPolytope, exponentSupport_monomial_of_ne_zero u hc, convexHull_singleton]

/-- Newton polytope of a nonzero constant polynomial `C c`. -/
theorem newtonPolytope_C_of_ne_zero {c : R} (hc : c ≠ 0) :
    (C c : MvPolynomial ι R).newtonPolytope = {0} := by
  rw [newtonPolytope, exponentSupport_C_of_ne_zero hc, convexHull_singleton]

/-- Newton polytope of `1` over a nontrivial commutative semiring is `{0}`. -/
@[simp] theorem newtonPolytope_one [Nontrivial R] :
    (1 : MvPolynomial ι R).newtonPolytope = {0} := newtonPolytope_C_of_ne_zero one_ne_zero

/-- Newton polytope of a generator `X i` over a nontrivial commutative semiring. -/
theorem newtonPolytope_X [Nontrivial R] (i : ι) :
    (X i : MvPolynomial ι R).newtonPolytope = {exponentCast (Finsupp.single i 1)} := by
  rw [newtonPolytope, exponentSupport_X i, convexHull_singleton]

/-- Every point of `f.newtonPolytope` lies in the nonnegative orthant of `ι → ℝ`. -/
theorem nonneg_of_mem_newtonPolytope {f : MvPolynomial ι R} {x : ι → ℝ}
    (hx : x ∈ f.newtonPolytope) (i : ι) :
    0 ≤ x i := by
  have hconv : Convex ℝ {y : ι → ℝ | 0 ≤ y i} := fun a ha b hb s t hs ht _ ↦
    add_nonneg (mul_nonneg hs ha) (mul_nonneg ht hb)
  refine convexHull_min ?_ hconv hx
  rintro y ⟨u, _, rfl⟩
  exact exponentCast_nonneg u i

/-- Every coordinate `x i` of a point `x ∈ f.newtonPolytope` is bounded above by `f.degreeOf i`. -/
theorem le_degreeOf_of_mem_newtonPolytope {f : MvPolynomial ι R} {x : ι → ℝ}
    (hx : x ∈ f.newtonPolytope) (i : ι) :
    x i ≤ (f.degreeOf i : ℝ) := by
  have hconv : Convex ℝ {y : ι → ℝ | y i ≤ (f.degreeOf i : ℝ)} := by
    intro a ha b hb s t hs ht hst
    calc
      s * a i + t * b i ≤ s * (f.degreeOf i : ℝ) + t * (f.degreeOf i : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left ha hs) (mul_le_mul_of_nonneg_left hb ht)
      _ = (s + t) * (f.degreeOf i : ℝ) := by ring
      _ = (f.degreeOf i : ℝ) := by rw [hst, one_mul]
  refine convexHull_min ?_ hconv hx
  rintro y ⟨u, hu, rfl⟩
  exact (Nat.cast_le (α := ℝ)).mpr (monomial_le_degreeOf i hu)

/-- Over a finite variable index type `ι`, the sum of coordinates of any point in
`f.newtonPolytope` is bounded above by `f.totalDegree`. -/
theorem sum_le_totalDegree_of_mem_newtonPolytope [Fintype ι] {f : MvPolynomial ι R} {x : ι → ℝ}
    (hx : x ∈ f.newtonPolytope) :
    ∑ i : ι, x i ≤ (f.totalDegree : ℝ) := by
  have hconv : Convex ℝ {y : ι → ℝ | ∑ i : ι, y i ≤ (f.totalDegree : ℝ)} := by
    intro a ha b hb s t hs ht hst
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum] at ha hb ⊢
    calc
      s * ∑ i : ι, a i + t * ∑ i : ι, b i
          ≤ s * (f.totalDegree : ℝ) + t * (f.totalDegree : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left ha hs) (mul_le_mul_of_nonneg_left hb ht)
      _ = (s + t) * (f.totalDegree : ℝ) := by ring
      _ = (f.totalDegree : ℝ) := by rw [hst, one_mul]
  refine convexHull_min ?_ hconv hx
  rintro y ⟨u, hu, rfl⟩
  have hdeg : ∑ i : ι, u i ≤ f.totalDegree := by
    have hsum : (u.sum fun _ e ↦ e) = ∑ i : ι, u i := Finsupp.sum_fintype _ _ (fun _ ↦ rfl)
    rw [← hsum]
    exact Finset.le_sup (f := fun s : ι →₀ ℕ ↦ s.sum fun _ e ↦ e) hu
  change ∑ i : ι, (u i : ℝ) ≤ (f.totalDegree : ℝ)
  exact_mod_cast hdeg

/-- Subadditivity of `MvPolynomial.newtonPolytope` under polynomial addition. -/
theorem newtonPolytope_add_subset (f g : MvPolynomial ι R) :
    (f + g).newtonPolytope ⊆ convexHull ℝ (f.newtonPolytope ∪ g.newtonPolytope) :=
  convexHull_mono ((exponentSupport_add_subset f g).trans
    (Set.union_subset_union f.subset_newtonPolytope g.subset_newtonPolytope))

/-- Minkowski submultiplicativity of `MvPolynomial.newtonPolytope` over any commutative semiring:
`(f * g).newtonPolytope ⊆ f.newtonPolytope + g.newtonPolytope`. -/
theorem newtonPolytope_mul_subset (f g : MvPolynomial ι R) :
    (f * g).newtonPolytope ⊆ f.newtonPolytope + g.newtonPolytope := by
  calc
    (f * g).newtonPolytope = convexHull ℝ (f * g).exponentSupport := rfl
    _ ⊆ convexHull ℝ (f.exponentSupport + g.exponentSupport) :=
      convexHull_mono (exponentSupport_mul_subset f g)
    _ = f.newtonPolytope + g.newtonPolytope :=
      convexHull_add f.exponentSupport g.exponentSupport

/-- Scalar multiplication by `C c` shrinks `MvPolynomial.newtonPolytope`. -/
theorem newtonPolytope_C_mul_subset (c : R) (f : MvPolynomial ι R) :
    (C c * f).newtonPolytope ⊆ f.newtonPolytope :=
  convexHull_mono (exponentSupport_C_mul_subset c f)

/-- Coefficient ring maps shrink `MvPolynomial.newtonPolytope`. -/
theorem newtonPolytope_map_subset (φ : R →+* S) (f : MvPolynomial ι R) :
    (f.map φ).newtonPolytope ⊆ f.newtonPolytope := convexHull_mono (exponentSupport_map_subset φ f)

/-- Every extreme point of `f.newtonPolytope` belongs to `f.exponentSupport`. -/
theorem extremePoints_newtonPolytope_subset (f : MvPolynomial ι R) :
    f.newtonPolytope.extremePoints ℝ ⊆ f.exponentSupport := extremePoints_convexHull_subset

end SemiringPolytope

section NoZeroDivisorsPolytope

variable {ι R : Type*} [CommSemiring R] [NoZeroDivisors R]

/-- **Krein–Milman vertex uniqueness**: every extreme point of `f.newtonPolytope + g.newtonPolytope`
belongs to `(f * g).exponentSupport` over any zero-divisor-free commutative semiring. -/
theorem extremePoints_add_newtonPolytope_subset_exponentSupport_mul (f g : MvPolynomial ι R) :
    (f.newtonPolytope + g.newtonPolytope).extremePoints ℝ ⊆ (f * g).exponentSupport := by
  classical
  intro z hz
  have hP_eq :
      f.newtonPolytope + g.newtonPolytope =
        convexHull ℝ (f.exponentSupport + g.exponentSupport) :=
    (convexHull_add f.exponentSupport g.exponentSupport).symm
  have hzS : z ∈ f.exponentSupport + g.exponentSupport := by
    rw [hP_eq] at hz
    exact extremePoints_convexHull_subset hz
  rcases Set.mem_add.mp hzS with ⟨x, hx, y, hy, rfl⟩
  rcases mem_exponentSupport_iff.mp hx with ⟨u₀, hu₀, rfl⟩
  rcases mem_exponentSupport_iff.mp hy with ⟨v₀, hv₀, rfl⟩
  have huniq :
      ∀ {u₁ v₁ : ι →₀ ℕ}, u₁ ∈ f.support → v₁ ∈ g.support →
        u₁ + v₁ = u₀ + v₀ → u₁ = u₀ ∧ v₁ = v₀ := by
    intro u₁ v₁ hu₁ hv₁ hsum
    let a : ι → ℝ := exponentCast (u₀ + v₁)
    let b : ι → ℝ := exponentCast (u₁ + v₀)
    have haP : a ∈ f.newtonPolytope + g.newtonPolytope := by
      rw [hP_eq]
      refine subset_convexHull ℝ _ ?_
      rw [show a = exponentCast u₀ + exponentCast v₁ from exponentCast_add u₀ v₁]
      exact Set.add_mem_add (exponentCast_mem_exponentSupport_iff.mpr hu₀)
        (exponentCast_mem_exponentSupport_iff.mpr hv₁)
    have hbP : b ∈ f.newtonPolytope + g.newtonPolytope := by
      rw [hP_eq]
      refine subset_convexHull ℝ _ ?_
      rw [show b = exponentCast u₁ + exponentCast v₀ from exponentCast_add u₁ v₀]
      exact Set.add_mem_add (exponentCast_mem_exponentSupport_iff.mpr hu₁)
        (exponentCast_mem_exponentSupport_iff.mpr hv₀)
    have hmid : exponentCast u₀ + exponentCast v₀ ∈ openSegment ℝ a b := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext i
      have hi : u₁ i + v₁ i = u₀ i + v₀ i := congrFun (congrArg DFunLike.coe hsum) i
      have hiR : (u₁ i : ℝ) + (v₁ i : ℝ) = (u₀ i : ℝ) + (v₀ i : ℝ) := by exact_mod_cast hi
      simp only [a, b, Pi.add_apply, Pi.smul_apply, smul_eq_mul, exponentCast_apply,
        FunLike.coe_add, Nat.cast_add]
      linarith
    have haz : a = exponentCast u₀ + exponentCast v₀ := hz.2 haP hbP hmid
    rw [← exponentCast_add] at haz
    have hv : v₁ = v₀ := add_left_cancel (exponentCast_injective haz)
    subst hv
    exact ⟨add_right_cancel hsum, rfl⟩
  have hw_mem : u₀ + v₀ ∈ (f * g).support := by
    rw [mem_support_iff, MvPolynomial.coeff_mul, Finset.sum_eq_single (u₀, v₀)]
    · exact mul_ne_zero (mem_support_iff.mp hu₀) (mem_support_iff.mp hv₀)
    · intro uv huv hne
      have huv_sum : uv.1 + uv.2 = u₀ + v₀ := Finset.mem_antidiagonal.mp huv
      by_cases h1 : uv.1 ∈ f.support
      · by_cases h2 : uv.2 ∈ g.support
        · obtain ⟨rfl, rfl⟩ := huniq h1 h2 huv_sum
          exact absurd rfl hne
        · rw [notMem_support_iff.mp h2, mul_zero]
      · rw [notMem_support_iff.mp h1, zero_mul]
    · intro hnot
      rw [Finset.mem_antidiagonal] at hnot
      exact absurd rfl hnot
  exact ⟨u₀ + v₀, hw_mem, exponentCast_add u₀ v₀⟩

/-- **Exact Minkowski additivity of Newton polytopes**: over any commutative semiring without zero
divisors (in particular any integral domain), `(f * g).newtonPolytope` equals the Minkowski sum
`f.newtonPolytope + g.newtonPolytope` for all `f, g : MvPolynomial ι R` (including `0`, since
`∅ + S = ∅`). -/
theorem newtonPolytope_mul (f g : MvPolynomial ι R) :
    (f * g).newtonPolytope = f.newtonPolytope + g.newtonPolytope := by
  refine Set.Subset.antisymm (newtonPolytope_mul_subset f g) ?_
  let P : Set (ι → ℝ) := f.newtonPolytope + g.newtonPolytope
  have hS_fin : (f.exponentSupport + g.exponentSupport).Finite :=
    f.finite_exponentSupport.add g.finite_exponentSupport
  have hP_eq : P = convexHull ℝ (f.exponentSupport + g.exponentSupport) :=
    (convexHull_add f.exponentSupport g.exponentSupport).symm
  have hP_compact : IsCompact P := hP_eq ▸ hS_fin.isCompact_convexHull ℝ
  have hP_convex : Convex ℝ P := hP_eq ▸ convex_convexHull ℝ _
  have hext : P.extremePoints ℝ ⊆ (f * g).newtonPolytope :=
    (extremePoints_add_newtonPolytope_subset_exponentSupport_mul f g).trans
      (subset_newtonPolytope (f * g))
  have hclos : closure (convexHull ℝ (P.extremePoints ℝ)) ⊆ (f * g).newtonPolytope :=
    closure_minimal (convexHull_min hext (convex_newtonPolytope (f * g)))
      (isClosed_newtonPolytope (f * g))
  rwa [closure_convexHull_extremePoints hP_compact hP_convex] at hclos

/-- Multiplying `f` by a nonzero scalar `C c` preserves `MvPolynomial.newtonPolytope` over a
zero-divisor-free commutative semiring. -/
theorem newtonPolytope_C_mul_of_ne_zero {c : R} (hc : c ≠ 0) (f : MvPolynomial ι R) :
    (C c * f).newtonPolytope = f.newtonPolytope := by
  rw [newtonPolytope_mul, newtonPolytope_C_of_ne_zero hc]
  simp

/-- Multiplying `f` by a nonzero monomial `monomial u c` translates `f.newtonPolytope` by
`exponentCast u`. -/
theorem newtonPolytope_monomial_mul_of_ne_zero (u : ι →₀ ℕ) {c : R} (hc : c ≠ 0)
    (f : MvPolynomial ι R) :
    (monomial u c * f).newtonPolytope = {exponentCast u} + f.newtonPolytope := by
  rw [newtonPolytope_mul, newtonPolytope_monomial_of_ne_zero u hc]

/-- Over a nontrivial zero-divisor-free commutative semiring, the Newton polytope of a finite
product equals the finite Minkowski sum of the factor Newton polytopes. -/
theorem newtonPolytope_prod [Nontrivial R] {α : Type*} (s : Finset α) (F : α → MvPolynomial ι R) :
    (∏ a ∈ s, F a).newtonPolytope = ∑ a ∈ s, (F a).newtonPolytope := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Set.singleton_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, newtonPolytope_mul, ih]

/-- For every positive exponent `k ≠ 0`, `(f ^ k).newtonPolytope = (k : ℝ) • f.newtonPolytope`
over a zero-divisor-free commutative semiring. -/
theorem newtonPolytope_pow (f : MvPolynomial ι R) {k : ℕ} (hk : k ≠ 0) :
    (f ^ k).newtonPolytope = (k : ℝ) • f.newtonPolytope := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', newtonPolytope_mul, ih (Nat.succ_ne_zero m)]
    have hadd := (convex_newtonPolytope f).add_smul zero_le_one (Nat.cast_nonneg (m + 1))
    simpa [Nat.cast_add, Nat.cast_one, add_comm] using hadd.symm

end NoZeroDivisorsPolytope

end MvPolynomial

/-! ### Decoupled univariate zero loci and the Bézout dichotomy -/

namespace Polynomial

section DecoupledZeroLocusSemiring

variable {R : Type*} [CommSemiring R] {n : ℕ}

/-- The *decoupled univariate zero locus* `Z_dec(p) = {x : Fin n → R | ∀ i, (p i).eval (x i) = 0}`
associated to an `n`-tuple of univariate polynomials `p : Fin n → R[X]`. -/
def decoupledZeroLocus (p : Fin n → R[X]) : Set (Fin n → R) := {x | ∀ i, (p i).eval (x i) = 0}

/-- Explicit set-builder definition of `Polynomial.decoupledZeroLocus`. -/
theorem decoupledZeroLocus_def (p : Fin n → R[X]) :
    decoupledZeroLocus p = {x | ∀ i, (p i).eval (x i) = 0} := rfl

/-- Membership characterization for `Polynomial.decoupledZeroLocus`. -/
@[simp, grind =] theorem mem_decoupledZeroLocus_iff {p : Fin n → R[X]} {x : Fin n → R} :
    x ∈ decoupledZeroLocus p ↔ ∀ i, (p i).eval (x i) = 0 := Iff.rfl

/-- `Polynomial.decoupledZeroLocus p` is the Cartesian product of the coordinate root sets
`{r : R | (p i).eval r = 0}`. -/
theorem decoupledZeroLocus_eq_univ_pi (p : Fin n → R[X]) :
    decoupledZeroLocus p = Set.pi Set.univ (fun i ↦ {r : R | (p i).eval r = 0}) := by
  ext x; simp

/-- The decoupled zero locus of the zero polynomial tuple is all of `Fin n → R`. -/
@[simp] theorem decoupledZeroLocus_zero : decoupledZeroLocus (0 : Fin n → R[X]) = Set.univ := by
  ext x; simp

/-- At dimension `n = 0`, `Polynomial.decoupledZeroLocus p` is `Set.univ`. -/
@[simp] theorem decoupledZeroLocus_fin_zero (p : Fin 0 → R[X]) :
    decoupledZeroLocus p = Set.univ := by
  ext x; simp

/-- If some coordinate polynomial is `C c` with `c ≠ 0`, `Polynomial.decoupledZeroLocus p` is
empty. -/
theorem decoupledZeroLocus_eq_empty_of_eq_C {p : Fin n → R[X]} {i : Fin n} {c : R}
    (hi : p i = C c) (hc : c ≠ 0) :
    decoupledZeroLocus p = ∅ := by
  ext x
  simp only [mem_decoupledZeroLocus_iff, Set.mem_empty_iff_false, iff_false, not_forall]
  exact ⟨i, by simpa [hi] using hc⟩

end DecoupledZeroLocusSemiring

section DecoupledZeroLocusDomain

variable {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}

/-- Over an integral domain, when every coordinate polynomial `p i` is nonzero,
`Polynomial.decoupledZeroLocus p` equals the coercion of
`Fintype.piFinset (fun i ↦ (p i).roots.toFinset)`. -/
theorem decoupledZeroLocus_eq_coe_piFinset [DecidableEq R] {p : Fin n → R[X]}
    (hp : ∀ i, p i ≠ 0) :
    decoupledZeroLocus p =
      ((Fintype.piFinset fun i ↦ (p i).roots.toFinset : Finset (Fin n → R)) :
        Set (Fin n → R)) := by
  ext x; simp [hp]

/-- Over an integral domain, whenever `∀ i, p i ≠ 0`, the decoupled zero locus
`Polynomial.decoupledZeroLocus p` is finite. -/
theorem finite_decoupledZeroLocus {p : Fin n → R[X]} (hp : ∀ i, p i ≠ 0) :
    (decoupledZeroLocus p).Finite := by
  classical
  rw [decoupledZeroLocus_eq_coe_piFinset hp]
  exact Finset.finite_toSet _

/-- **Univariate decoupled Bézout bound**: over an integral domain, whenever `∀ i, p i ≠ 0`, the
decoupled zero locus `Polynomial.decoupledZeroLocus p` has cardinality at most
`∏ i, (p i).natDegree`. -/
theorem ncard_decoupledZeroLocus_le {p : Fin n → R[X]} (hp : ∀ i, p i ≠ 0) :
    (decoupledZeroLocus p).ncard ≤ ∏ i : Fin n, (p i).natDegree := by
  classical
  rw [decoupledZeroLocus_eq_coe_piFinset hp, Set.ncard_coe_finset, Fintype.card_piFinset]
  exact Finset.prod_le_prod fun i _ ↦
    (Multiset.toFinset_card_le _).trans (card_roots' (p i))

/-- **Decoupled Bézout dichotomy**: over an infinite integral domain `R`, every `p : Fin n → R[X]`
has either an infinite decoupled zero locus or cardinality bounded by `∏ i, (p i).natDegree`. -/
theorem infinite_or_ncard_decoupledZeroLocus_le [Infinite R] (p : Fin n → R[X]) :
    (decoupledZeroLocus p).Infinite ∨
      (decoupledZeroLocus p).ncard ≤ ∏ i : Fin n, (p i).natDegree := by
  by_cases hp : ∀ i, p i ≠ 0
  · exact Or.inr (ncard_decoupledZeroLocus_le hp)
  · push Not at hp
    rcases hp with ⟨i₀, hi₀⟩
    by_cases hne : (decoupledZeroLocus p).Nonempty
    · refine Or.inl ?_
      rcases hne with ⟨x₀, hx₀⟩
      classical
      refine Set.infinite_of_injective_forall_mem (Function.update_injective x₀ i₀) fun r ↦ ?_
      rw [mem_decoupledZeroLocus_iff]
      intro i
      by_cases hi : i = i₀
      · subst hi; simp [hi₀]
      · simpa [Function.update_of_ne hi] using hx₀ i
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact Or.inr (by simp)

end DecoupledZeroLocusDomain

end Polynomial

/-! ### Total-degree homotopy continuation and start-system roots of unity -/

namespace MvPolynomial

section StartRootSet

/-- The *start-system root set* `S_R(d) = {x : Fin n → R | ∀ i, x i ^ d i = 1}` of degree tuple
`d : Fin n → ℕ` over a commutative semiring `R`. -/
def startRootSet (R : Type*) [CommSemiring R] {n : ℕ} (d : Fin n → ℕ) : Set (Fin n → R) :=
  {x | ∀ i, x i ^ d i = 1}

/-- Explicit set-builder formula for `MvPolynomial.startRootSet`. -/
theorem startRootSet_def (R : Type*) [CommSemiring R] {n : ℕ} (d : Fin n → ℕ) :
    startRootSet R d = {x | ∀ i, x i ^ d i = 1} := rfl

/-- Membership characterization for `MvPolynomial.startRootSet`. -/
@[simp, grind =] theorem mem_startRootSet_iff {R : Type*} [CommSemiring R] {n : ℕ} {d : Fin n → ℕ}
    {x : Fin n → R} :
    x ∈ startRootSet R d ↔ ∀ i, x i ^ d i = 1 := Iff.rfl

/-- The all-ones vector `1 : Fin n → R` always belongs to `MvPolynomial.startRootSet R d`. -/
theorem one_mem_startRootSet (R : Type*) [CommSemiring R] {n : ℕ} (d : Fin n → ℕ) :
    (1 : Fin n → R) ∈ startRootSet R d := fun _ ↦ by simp

/-- `MvPolynomial.startRootSet R d` is always nonempty. -/
theorem startRootSet_nonempty (R : Type*) [CommSemiring R] {n : ℕ} (d : Fin n → ℕ) :
    (startRootSet R d).Nonempty := ⟨1, one_mem_startRootSet R d⟩

/-- Over a commutative ring, `MvPolynomial.startRootSet R d` coincides with the decoupled zero locus
of the binomial tuple `i ↦ X ^ d i - 1`. -/
theorem startRootSet_eq_decoupledZeroLocus (R : Type*) [CommRing R] {n : ℕ} (d : Fin n → ℕ) :
    startRootSet R d = Polynomial.decoupledZeroLocus (fun i ↦ Polynomial.X ^ d i - 1) := by
  ext x; simp [sub_eq_zero]

/-- Explicit equivalence `startRootSet R d ≃ ∀ i : Fin n, rootsOfUnity (d i) R` over any
commutative semiring `R` whenever all exponents `d i` are positive. -/
def startRootSetEquivRootsOfUnity {R : Type*} [CommSemiring R] {n : ℕ} {d : Fin n → ℕ}
    (hd : ∀ i, 0 < d i) :
    startRootSet R d ≃ ∀ i : Fin n, rootsOfUnity (d i) R where
  toFun x i :=
    let _ : NeZero (d i) := ⟨(hd i).ne'⟩
    rootsOfUnity.mkOfPowEq (x.val i) (x.property i)
  invFun ζ := ⟨fun i ↦ ((ζ i : Rˣ) : R),
    fun i ↦ (mem_rootsOfUnity' (d i) (ζ i).val).mp (ζ i).property⟩
  left_inv x := Subtype.ext (funext fun i ↦ by
    let _ : NeZero (d i) := ⟨(hd i).ne'⟩
    exact rootsOfUnity.coe_mkOfPowEq (h := x.property i))
  right_inv ζ := funext fun i ↦ rootsOfUnity.coe_injective (by
    let _ : NeZero (d i) := ⟨(hd i).ne'⟩
    exact rootsOfUnity.coe_mkOfPowEq (h := (mem_rootsOfUnity' (d i) (ζ i).val).mp (ζ i).property))

/-- Underlying coordinate value of `MvPolynomial.startRootSetEquivRootsOfUnity`. -/
@[simp] theorem coe_startRootSetEquivRootsOfUnity_apply {R : Type*} [CommSemiring R] {n : ℕ}
    {d : Fin n → ℕ} (hd : ∀ i, 0 < d i) (x : startRootSet R d) (i : Fin n) :
    (((startRootSetEquivRootsOfUnity hd x i : Rˣ) : R)) = x.val i := by
  let _ : NeZero (d i) := ⟨(hd i).ne'⟩
  exact rootsOfUnity.coe_mkOfPowEq (h := x.property i)

/-- Inverse coordinate evaluation of `MvPolynomial.startRootSetEquivRootsOfUnity`. -/
@[simp] theorem startRootSetEquivRootsOfUnity_symm_apply {R : Type*} [CommSemiring R] {n : ℕ}
    {d : Fin n → ℕ} (hd : ∀ i, 0 < d i) (ζ : ∀ i : Fin n, rootsOfUnity (d i) R) (i : Fin n) :
    ((startRootSetEquivRootsOfUnity hd).symm ζ : Fin n → R) i = ((ζ i : Rˣ) : R) := by
  simp [startRootSetEquivRootsOfUnity]

/-- Over `ℂ`, whenever `∀ i, 0 < d i`, `MvPolynomial.startRootSet ℂ d` is finite. -/
theorem finite_startRootSet_complex {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, 0 < d i) :
    (startRootSet ℂ d).Finite := by
  have : ∀ i : Fin n, Finite (rootsOfUnity (d i) ℂ) := fun i ↦ by
    have : NeZero (d i) := ⟨(hd i).ne'⟩
    refine Nat.finite_of_card_ne_zero ?_
    rw [Complex.card_rootsOfUnity (d i)]
    exact (hd i).ne'
  have : Finite (startRootSet ℂ d) := Finite.of_equiv _ (startRootSetEquivRootsOfUnity hd).symm
  exact Set.toFinite (startRootSet ℂ d)

/-- Over `ℂ`, whenever `∀ i, 0 < d i`, `MvPolynomial.startRootSet ℂ d` has exact cardinality
`∏ i, d i`. -/
theorem ncard_startRootSet_complex {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, 0 < d i) :
    (startRootSet ℂ d).ncard = ∏ i : Fin n, d i := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (startRootSetEquivRootsOfUnity hd), Nat.card_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have : NeZero (d i) := ⟨(hd i).ne'⟩
  exact Complex.card_rootsOfUnity (d i)

end StartRootSet

section TotalDegreeHomotopy

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The `i`-th *total-degree homotopy polynomial*
`H_i^tot(f, t) = C (1 - t) * f i + C t * (X i ^ (f i).totalDegree - 1)` for a square polynomial
system `f : Fin n → MvPolynomial (Fin n) R` and continuation parameter `t : R`. -/
noncomputable def totalDegreeHomotopy (f : Fin n → MvPolynomial (Fin n) R) (t : R) (i : Fin n) :
    MvPolynomial (Fin n) R := C (1 - t) * f i + C t * (X i ^ (f i).totalDegree - 1)

/-- Explicit defining formula for `MvPolynomial.totalDegreeHomotopy`. -/
theorem totalDegreeHomotopy_def (f : Fin n → MvPolynomial (Fin n) R) (t : R) (i : Fin n) :
    totalDegreeHomotopy f t i = C (1 - t) * f i + C t * (X i ^ (f i).totalDegree - 1) := rfl

/-- At `t = 0`, `MvPolynomial.totalDegreeHomotopy f 0 i` recovers the target polynomial `f i`. -/
@[simp, grind =] theorem totalDegreeHomotopy_zero (f : Fin n → MvPolynomial (Fin n) R) (i : Fin n) :
    totalDegreeHomotopy f 0 i = f i := by
  simp [totalDegreeHomotopy]

/-- At `t = 1`, `MvPolynomial.totalDegreeHomotopy f 1 i` equals the start binomial
`X i ^ (f i).totalDegree - 1`. -/
@[simp, grind =] theorem totalDegreeHomotopy_one (f : Fin n → MvPolynomial (Fin n) R) (i : Fin n) :
    totalDegreeHomotopy f 1 i = X i ^ (f i).totalDegree - 1 := by
  simp [totalDegreeHomotopy]

/-- Evaluation formula for `MvPolynomial.totalDegreeHomotopy` at a point `x : Fin n → R`. -/
@[simp, grind =]
theorem eval_totalDegreeHomotopy (f : Fin n → MvPolynomial (Fin n) R) (t : R) (i : Fin n)
    (x : Fin n → R) :
    eval x (totalDegreeHomotopy f t i) =
      (1 - t) * eval x (f i) + t * (x i ^ (f i).totalDegree - 1) := by
  simp [totalDegreeHomotopy]

/-- At `t = 0`, the common zero locus of `MvPolynomial.totalDegreeHomotopy f 0` equals the common
zero locus of `f`. -/
theorem setOf_eval_totalDegreeHomotopy_zero_eq_zero (f : Fin n → MvPolynomial (Fin n) R) :
    {x : Fin n → R | ∀ i, eval x (totalDegreeHomotopy f 0 i) = 0} =
      {x : Fin n → R | ∀ i, eval x (f i) = 0} := by
  ext x; simp

/-- At `t = 1`, the common zero locus of `MvPolynomial.totalDegreeHomotopy f 1` equals
`MvPolynomial.startRootSet R (fun i ↦ (f i).totalDegree)`. -/
theorem setOf_eval_totalDegreeHomotopy_one_eq_zero (f : Fin n → MvPolynomial (Fin n) R) :
    {x : Fin n → R | ∀ i, eval x (totalDegreeHomotopy f 1 i) = 0} =
      startRootSet R (fun i ↦ (f i).totalDegree) := by
  ext x; simp [sub_eq_zero]

/-- **Start-system root count for total-degree homotopy**: over `ℂ`, for any square system
`f : Fin n → MvPolynomial (Fin n) ℂ` with `∀ i, 0 < (f i).totalDegree`, the common zero locus of
`MvPolynomial.totalDegreeHomotopy f 1` has exact cardinality `∏ i, (f i).totalDegree`. -/
theorem ncard_zeroLocus_totalDegreeHomotopy_one_complex
    (f : Fin n → MvPolynomial (Fin n) ℂ) (hf : ∀ i, 0 < (f i).totalDegree) :
    {x : Fin n → ℂ | ∀ i, eval x (totalDegreeHomotopy f 1 i) = 0}.ncard =
      ∏ i : Fin n, (f i).totalDegree := by
  rw [setOf_eval_totalDegreeHomotopy_one_eq_zero, ncard_startRootSet_complex hf]

end TotalDegreeHomotopy

/-! ### Huber–Sturmfels polyhedral homotopy continuation -/

section PolyhedralHomotopySemiring

variable {ι R : Type*} [CommSemiring R]

/-- The *Huber–Sturmfels polyhedral homotopy polynomial*
`h_ω(f, t) = ∑ u ∈ f.support, monomial u (f.coeff u * t ^ ω u)` associated to a multivariate
polynomial `f : MvPolynomial ι R`, a lifting function `ω : (ι →₀ ℕ) → ℕ`, and parameter `t : R`. -/
noncomputable def polyhedralHomotopy (f : MvPolynomial ι R) (ω : (ι →₀ ℕ) → ℕ) (t : R) :
    MvPolynomial ι R := ∑ u ∈ f.support, monomial u (f.coeff u * t ^ ω u)

/-- Explicit finite-sum formula for `MvPolynomial.polyhedralHomotopy`. -/
theorem polyhedralHomotopy_def (f : MvPolynomial ι R) (ω : (ι →₀ ℕ) → ℕ) (t : R) :
    polyhedralHomotopy f ω t = ∑ u ∈ f.support, monomial u (f.coeff u * t ^ ω u) := rfl

/-- Coefficient formula `(polyhedralHomotopy f ω t).coeff u = f.coeff u * t ^ ω u`. -/
@[simp, grind =] theorem coeff_polyhedralHomotopy (f : MvPolynomial ι R) (ω : (ι →₀ ℕ) → ℕ) (t : R)
    (u : ι →₀ ℕ) :
    (polyhedralHomotopy f ω t).coeff u = f.coeff u * t ^ ω u := by
  classical
  rw [polyhedralHomotopy, coeff_sum]
  by_cases hu : u ∈ f.support
  · rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hvu
      rw [coeff_monomial, ite_eq_right hvu.symm]
    · intro hnot
      exact absurd hu hnot
  · rw [notMem_support_iff.mp hu, zero_mul]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hvu : v ≠ u := fun h ↦ hu (h ▸ hv)
    rw [coeff_monomial, ite_eq_right hvu.symm]

/-- The polyhedral homotopy of the zero polynomial is identically zero. -/
@[simp, grind =] theorem polyhedralHomotopy_zero_left (ω : (ι →₀ ℕ) → ℕ) (t : R) :
    polyhedralHomotopy (0 : MvPolynomial ι R) ω t = 0 := by
  ext u; simp

/-- At `t = 1`, `MvPolynomial.polyhedralHomotopy f ω 1` recovers `f`. -/
@[simp, grind =] theorem polyhedralHomotopy_one (f : MvPolynomial ι R) (ω : (ι →₀ ℕ) → ℕ) :
    polyhedralHomotopy f ω 1 = f := by
  ext u; simp

/-- For the zero lifting function `ω = 0`, `MvPolynomial.polyhedralHomotopy f 0 t` equals `f`. -/
@[simp, grind =] theorem polyhedralHomotopy_zero_weight (f : MvPolynomial ι R) (t : R) :
    polyhedralHomotopy f 0 t = f := by
  ext u; simp

/-- At `t = 0`, `MvPolynomial.polyhedralHomotopy f ω 0` retains precisely the monomials of `f`
with lifting weight `ω u = 0`. -/
theorem coeff_polyhedralHomotopy_zero (f : MvPolynomial ι R) (ω : (ι →₀ ℕ) → ℕ) (u : ι →₀ ℕ) :
    (polyhedralHomotopy f ω 0).coeff u = if ω u = 0 then f.coeff u else 0 := by
  rw [coeff_polyhedralHomotopy]
  by_cases hω : ω u = 0
  · simp [hω]
  · simp [hω, zero_pow hω]

/-- Additivity of `MvPolynomial.polyhedralHomotopy` in the polynomial argument `f`. -/
theorem polyhedralHomotopy_add (f g : MvPolynomial ι R) (ω : (ι →₀ ℕ) → ℕ) (t : R) :
    polyhedralHomotopy (f + g) ω t = polyhedralHomotopy f ω t + polyhedralHomotopy g ω t := by
  ext u; simp [add_mul]

/-- Scalar linearity of `MvPolynomial.polyhedralHomotopy` in `C c * f`. -/
theorem polyhedralHomotopy_C_mul (c : R) (f : MvPolynomial ι R) (ω : (ι →₀ ℕ) → ℕ) (t : R) :
    polyhedralHomotopy (C c * f) ω t = C c * polyhedralHomotopy f ω t := by
  ext u; simp [mul_assoc]

/-- Action of `MvPolynomial.polyhedralHomotopy` on a single monomial `monomial u c`. -/
@[simp] theorem polyhedralHomotopy_monomial (u : ι →₀ ℕ) (c : R) (ω : (ι →₀ ℕ) → ℕ) (t : R) :
    polyhedralHomotopy (monomial u c) ω t = monomial u (c * t ^ ω u) := by
  classical
  ext v
  by_cases hvu : v = u
  · subst hvu; simp
  · simp [coeff_monomial, hvu]

/-- Iterating `MvPolynomial.polyhedralHomotopy` at the same parameter `t` adds lifting weights. -/
theorem polyhedralHomotopy_polyhedralHomotopy (f : MvPolynomial ι R)
    (ω₁ ω₂ : (ι →₀ ℕ) → ℕ) (t : R) :
    polyhedralHomotopy (polyhedralHomotopy f ω₁ t) ω₂ t =
      polyhedralHomotopy f (ω₁ + ω₂) t := by
  ext u; simp [pow_add, mul_assoc]

/-- Multiplicative composition of parameters in `MvPolynomial.polyhedralHomotopy`. -/
theorem polyhedralHomotopy_mul_param (f : MvPolynomial ι R) (ω : (ι →₀ ℕ) → ℕ) (s t : R) :
    polyhedralHomotopy f ω (s * t) =
      polyhedralHomotopy (polyhedralHomotopy f ω s) ω t := by
  ext u; simp [mul_pow, mul_assoc]

/-- The `.support` of `MvPolynomial.polyhedralHomotopy f ω t` is always contained in `f.support`. -/
theorem support_polyhedralHomotopy_subset (f : MvPolynomial ι R) (ω : (ι →₀ ℕ) → ℕ) (t : R) :
    (polyhedralHomotopy f ω t).support ⊆ f.support := by
  intro u hu
  rw [mem_support_iff, coeff_polyhedralHomotopy] at hu
  exact mem_support_iff.mpr (left_ne_zero_of_mul hu)

/-- The real exponent support of `MvPolynomial.polyhedralHomotopy f ω t` is contained in
`f.exponentSupport`. -/
theorem exponentSupport_polyhedralHomotopy_subset (f : MvPolynomial ι R) (ω : (ι →₀ ℕ) → ℕ)
    (t : R) :
    (polyhedralHomotopy f ω t).exponentSupport ⊆ f.exponentSupport :=
  exponentSupport_mono_of_support_subset (support_polyhedralHomotopy_subset f ω t)

/-- The Newton polytope of `MvPolynomial.polyhedralHomotopy f ω t` is contained in
`f.newtonPolytope`. -/
theorem newtonPolytope_polyhedralHomotopy_subset (f : MvPolynomial ι R) (ω : (ι →₀ ℕ) → ℕ)
    (t : R) :
    (polyhedralHomotopy f ω t).newtonPolytope ⊆ f.newtonPolytope :=
  newtonPolytope_mono_of_support_subset (support_polyhedralHomotopy_subset f ω t)

end PolyhedralHomotopySemiring

section PolyhedralHomotopyNoZeroDivisors

variable {ι R : Type*} [CommSemiring R] [NoZeroDivisors R]

/-- Over a commutative semiring without zero divisors (in particular any integral domain), whenever
`t ≠ 0`, `MvPolynomial.polyhedralHomotopy f ω t` has exact support `f.support`. -/
theorem support_polyhedralHomotopy_of_ne_zero (f : MvPolynomial ι R) (ω : (ι →₀ ℕ) → ℕ)
    {t : R} (ht : t ≠ 0) :
    (polyhedralHomotopy f ω t).support = f.support := by
  ext u
  simp only [mem_support_iff, coeff_polyhedralHomotopy]
  exact ⟨fun h ↦ left_ne_zero_of_mul h, fun h ↦ mul_ne_zero h (pow_ne_zero _ ht)⟩

/-- Over a commutative semiring without zero divisors, whenever `t ≠ 0`,
`MvPolynomial.polyhedralHomotopy f ω t` has exact real exponent support `f.exponentSupport`. -/
theorem exponentSupport_polyhedralHomotopy_of_ne_zero (f : MvPolynomial ι R) (ω : (ι →₀ ℕ) → ℕ)
    {t : R} (ht : t ≠ 0) :
    (polyhedralHomotopy f ω t).exponentSupport = f.exponentSupport :=
  exponentSupport_eq_of_support_eq (support_polyhedralHomotopy_of_ne_zero f ω ht)

/-- Over a commutative semiring without zero divisors (in particular any integral domain), whenever
`t ≠ 0`, `MvPolynomial.polyhedralHomotopy f ω t` preserves `f.newtonPolytope`. -/
theorem newtonPolytope_polyhedralHomotopy_of_ne_zero (f : MvPolynomial ι R) (ω : (ι →₀ ℕ) → ℕ)
    {t : R} (ht : t ≠ 0) :
    (polyhedralHomotopy f ω t).newtonPolytope = f.newtonPolytope :=
  newtonPolytope_eq_of_support_eq (support_polyhedralHomotopy_of_ne_zero f ω ht)

end PolyhedralHomotopyNoZeroDivisors

/-! ### Non-vacuity and non-tautology witnesses over `ℤ[X₀, X₁]` and `ℤ[X]` -/

section Witnesses

/-- Concrete nontrivial witness in `ℤ[X₀, X₁]` whose Newton polytope is nonempty and strictly
contains interior rational convex combinations of its exponent vertices. -/
theorem exists_newtonPolytope_nonempty_int :
    ∃ f : MvPolynomial (Fin 2) ℤ,
      f.newtonPolytope.Nonempty ∧ (![(1 / 2 : ℝ), (1 / 2 : ℝ)] : Fin 2 → ℝ) ∈ f.newtonPolytope := by
  have hne01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := by
    intro h
    have h0 := Finsupp.ext_iff.mp h 0
    simp at h0
  refine ⟨X 0 + X 1, ?_, ?_⟩
  · rw [newtonPolytope_nonempty_iff]
    intro h0
    have hcoeff :=
      congrArg (fun q : MvPolynomial (Fin 2) ℤ ↦ q.coeff (Finsupp.single (0 : Fin 2) 1)) h0
    simp [coeff_X, hne01] at hcoeff
  · have h0_supp : Finsupp.single (0 : Fin 2) 1 ∈ (X 0 + X 1 : MvPolynomial (Fin 2) ℤ).support := by
      rw [mem_support_iff]
      simp [coeff_X, hne01]
    have h1_supp : Finsupp.single (1 : Fin 2) 1 ∈ (X 0 + X 1 : MvPolynomial (Fin 2) ℤ).support := by
      rw [mem_support_iff]
      simp [coeff_X, hne01.symm]
    have h0 := exponentCast_mem_newtonPolytope h0_supp
    have h1 := exponentCast_mem_newtonPolytope h1_supp
    have hmid := (convex_newtonPolytope (X 0 + X 1 : MvPolynomial (Fin 2) ℤ)) h0 h1
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    convert hmid using 1
    ext i
    fin_cases i <;> simp

/-- Concrete negative witness in `ℤ[X₀, X₁]` whose Newton polytope is empty, and a nonzero
witness in `ℤ[X₀, X₁]` whose Newton polytope does not contain `![1, 1]`. -/
theorem exists_newtonPolytope_empty_int :
    (∃ f : MvPolynomial (Fin 2) ℤ, ¬ f.newtonPolytope.Nonempty) ∧
      ∃ g : MvPolynomial (Fin 2) ℤ, g ≠ 0 ∧ (![(1 : ℝ), 1] : Fin 2 → ℝ) ∉ g.newtonPolytope := by
  refine ⟨⟨0, by simp⟩, ⟨1, one_ne_zero, ?_⟩⟩
  rw [newtonPolytope_one, Set.mem_singleton_iff]
  intro h
  have h0 := congrFun h 0
  norm_num at h0

end Witnesses

end MvPolynomial

namespace Polynomial

section Witnesses

/-- Concrete nontrivial witness over `ℤ[X]`: the decoupled quadratic system
`(X ^ 2 - 1, X ^ 2 - 4)` on `ℤ²` is finite with exact cardinality `4 = 2 * 2`. -/
theorem exists_decoupledZeroLocus_ncard_eq_four_int :
    ∃ p : Fin 2 → ℤ[X],
      (∀ i, p i ≠ 0) ∧ (decoupledZeroLocus p).Finite ∧ (decoupledZeroLocus p).ncard = 4 := by
  let p : Fin 2 → ℤ[X] := ![X ^ 2 - 1, X ^ 2 - 4]
  have hp0 : p 0 ≠ 0 := fun h ↦ by
    have hc := congrArg (fun q : ℤ[X] ↦ q.eval 0) h; norm_num [p] at hc
  have hp1 : p 1 ≠ 0 := fun h ↦ by
    have hc := congrArg (fun q : ℤ[X] ↦ q.eval 0) h; norm_num [p] at hc
  have hp : ∀ i, p i ≠ 0 := fun i ↦ by fin_cases i <;> assumption
  let S : Finset (Fin 2 → ℤ) := {![1, 2], ![1, -2], ![-1, 2], ![-1, -2]}
  have hS_eq : decoupledZeroLocus p = (S : Set (Fin 2 → ℤ)) := by
    ext x
    simp only [S, mem_decoupledZeroLocus_iff, Fin.forall_fin_two, p, Matrix.cons_val_zero,
      Matrix.cons_val_one, eval_sub, eval_pow, eval_X, eval_one, eval_ofNat, sub_eq_zero,
      Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hx0 : x 0 ^ 2 = 1 ↔ x 0 = 1 ∨ x 0 = -1 := by simp [sq_eq_one_iff]
    have hx1 : x 1 ^ 2 = 4 ↔ x 1 = 2 ∨ x 1 = -2 := by
      rw [show (4 : ℤ) = 2 ^ 2 by norm_num, sq_eq_sq_iff_eq_or_eq_neg]
    rw [hx0, hx1]
    constructor
    · rintro ⟨r0 | r0, r1 | r1⟩
      · exact Or.inl (by ext i; fin_cases i <;> simp [r0, r1])
      · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [r0, r1]))
      · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [r0, r1])))
      · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simp [r0, r1])))
    · rintro (rfl | rfl | rfl | rfl) <;> simp
  have hcard : S.card = 4 := by decide
  refine ⟨p, hp, finite_decoupledZeroLocus hp, ?_⟩
  rw [hS_eq, Set.ncard_coe_finset, hcard]

/-- Concrete witness of the infinite branch of the Bézout dichotomy over `ℤ[X]`: the system
`(0, X - 1)` on `ℤ²` has an infinite decoupled zero locus `ℤ × {1}`. -/
theorem exists_decoupledZeroLocus_infinite_int :
    ∃ p : Fin 2 → ℤ[X], (decoupledZeroLocus p).Infinite := by
  let p : Fin 2 → ℤ[X] := ![0, X - 1]
  refine ⟨p, Set.infinite_of_injective_forall_mem (f := fun z : ℤ ↦ ![z, 1])
    (fun a b hab ↦ congrFun hab 0) fun z ↦ ?_⟩
  rw [mem_decoupledZeroLocus_iff]
  intro i
  fin_cases i <;> simp [p]

end Witnesses

end Polynomial
