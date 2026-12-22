module

public import PaperLib.Algebra.Tropical.NewtonPolytope

import Mathlib.Analysis.Convex.Topology
import TauCeti.Analysis.Convex.Extreme

/-!
# Joint Newton Polytopes, Lattice Polytopes, and Homothety Indivisibility

This module develops the convex-geometric theory of joint Newton polytopes for indexed families of
multivariate polynomials, nonnegative lattice points, lattice polytopes in `ι → ℝ`, and an
extreme-point criterion for homothety indivisibility:

1. **Joint Exponent Supports and Joint Newton Polytopes**:
   For an indexed family `f : α → MvPolynomial ι R` over any commutative semiring `R`,
   `MvPolynomial.jointExponentSupport f = ⋃ i, (f i).exponentSupport` collects the real exponent
   vectors of all members, and
   `MvPolynomial.jointNewtonPolytope f = convexHull ℝ (jointExponentSupport f)` is their joint
   Newton polytope. We establish finiteness and compactness under `[Finite α]`, convexity,
   equivalence with `convexHull ℝ (⋃ i, (f i).newtonPolytope)`, the convex-set containment
   characterization `jointNewtonPolytope_subset_iff`, monotonicity, reindexing invariance,
   singleton/empty evaluations, coordinate nonnegativity, and containment for finite `R`-linear
   combinations `∑ i ∈ s, C (c i) * f i`.
2. **Nonnegative Lattice Points, Dilation Containment, and Lattice Polytopes**:
   `MvPolynomial.nonnegLatticePoints P = {u : ι →₀ ℕ | exponentCast u ∈ P}` records the
   nonnegative integer exponent vectors lying in `P ⊆ ι → ℝ`. Using `MvPolynomial.intCastVec`
   and `MvPolynomial.IsLatticePolytope`, we prove that every single and finite-family joint Newton
   polytope is a lattice polytope, establish dilation containment
   `MvPolynomial.jointNewtonPolytope_subset_smul_iff`, and show that every extreme point of a
   lattice polytope is an integer lattice vector.
3. **Extreme-Point Criteria and Homothety Indivisibility**:
   A strict maximizer or minimizer of a real linear functional is an extreme point
   (`MvPolynomial.mem_extremePoints_of_strict_max`,
   `MvPolynomial.mem_extremePoints_of_strict_min`), and nonzero scalar dilations commute with
   `Set.extremePoints` (`MvPolynomial.extremePoints_smul_of_ne_zero`). Consequently, if
   `exponentCast u ∈ P.extremePoints ℝ` has a coordinate not divisible by `d : ℕ` (in particular,
   equal to `1` for any `2 ≤ d`), then `P` cannot equal `(d : ℝ) • Q` for any lattice polytope `Q`
   (`MvPolynomial.not_eq_nsmul_latticePolytope_of_extremePoint`,
   `MvPolynomial.not_eq_nsmul_latticePolytope_of_extremePoint_eq_one`), complemented by nontrivial
   indivisible and dilated witnesses over `ℤ[X₀, X₁]`.

## Main declarations

* `MvPolynomial.jointExponentSupport`, `MvPolynomial.jointNewtonPolytope`
* `MvPolynomial.convex_jointNewtonPolytope`, `MvPolynomial.isCompact_jointNewtonPolytope`,
  `MvPolynomial.isClosed_jointNewtonPolytope`,
  `MvPolynomial.jointNewtonPolytope_eq_convexHull_iUnion_newtonPolytope`,
  `MvPolynomial.jointNewtonPolytope_subset_iff`, `MvPolynomial.jointNewtonPolytope_mono`,
  `MvPolynomial.jointNewtonPolytope_comp_equiv`, `MvPolynomial.jointNewtonPolytope_unique`,
  `MvPolynomial.jointNewtonPolytope_empty`, `MvPolynomial.jointNewtonPolytope_nonempty_iff`,
  `MvPolynomial.jointNewtonPolytope_linearComb_subset`
* `MvPolynomial.nonnegLatticePoints`, `MvPolynomial.jointNewtonPolytope_subset_smul_iff`
* `MvPolynomial.intCastVec`, `MvPolynomial.IsLatticePolytope`,
  `MvPolynomial.isLatticePolytope_jointNewtonPolytope`
* `MvPolynomial.mem_extremePoints_of_strict_max`, `MvPolynomial.mem_extremePoints_of_strict_min`,
  `MvPolynomial.extremePoints_smul_of_ne_zero`,
  `MvPolynomial.not_eq_nsmul_latticePolytope_of_extremePoint`,
  `MvPolynomial.not_eq_nsmul_latticePolytope_of_extremePoint_eq_one`
* `MvPolynomial.exists_jointNewtonPolytope_indivisible_int`,
  `MvPolynomial.exists_jointNewtonPolytope_dilation_int`,
  `MvPolynomial.exists_not_isLatticePolytope`
-/

@[expose] public section

open scoped Pointwise

namespace MvPolynomial

/-! ### Joint exponent supports and joint Newton polytopes -/

section JointExponentSupport

variable {ι α R : Type*} [CommSemiring R]

/-- The *joint real exponent support* `⋃ i, (f i).exponentSupport` of an indexed family
`f : α → MvPolynomial ι R` of multivariate polynomials. -/
def jointExponentSupport (f : α → MvPolynomial ι R) : Set (ι → ℝ) :=
  ⋃ i, (f i).exponentSupport

/-- Explicit defining formula for `MvPolynomial.jointExponentSupport`. -/
theorem jointExponentSupport_def (f : α → MvPolynomial ι R) :
    jointExponentSupport f = ⋃ i, (f i).exponentSupport := rfl

/-- Membership characterization for `MvPolynomial.jointExponentSupport`. -/
@[simp, grind =] theorem mem_jointExponentSupport_iff {f : α → MvPolynomial ι R} {x : ι → ℝ} :
    x ∈ jointExponentSupport f ↔ ∃ i, x ∈ (f i).exponentSupport := Set.mem_iUnion

/-- `exponentCast u` belongs to `jointExponentSupport f` if and only if `u ∈ (f i).support` for
some index `i`. -/
theorem exponentCast_mem_jointExponentSupport_iff {f : α → MvPolynomial ι R} {u : ι →₀ ℕ} :
    exponentCast u ∈ jointExponentSupport f ↔ ∃ i, u ∈ (f i).support := by
  simp

/-- Each individual real exponent support `(f i).exponentSupport` is contained in
`jointExponentSupport f`. -/
theorem exponentSupport_subset_jointExponentSupport (f : α → MvPolynomial ι R) (i : α) :
    (f i).exponentSupport ⊆ jointExponentSupport f :=
  Set.subset_iUnion (fun j ↦ (f j).exponentSupport) i

/-- The joint exponent support of a finite family of multivariate polynomials is finite. -/
theorem finite_jointExponentSupport [Finite α] (f : α → MvPolynomial ι R) :
    (jointExponentSupport f).Finite :=
  Set.finite_iUnion fun i ↦ (f i).finite_exponentSupport

/-- The zero family has empty joint exponent support. -/
@[simp, grind =] theorem jointExponentSupport_zero :
    jointExponentSupport (0 : α → MvPolynomial ι R) = ∅ := by
  ext x; simp

/-- The joint exponent support of `f` is empty if and only if every `f i` is zero. -/
@[simp, grind =] theorem jointExponentSupport_eq_empty_iff {f : α → MvPolynomial ι R} :
    jointExponentSupport f = ∅ ↔ ∀ i, f i = 0 := by
  simp [jointExponentSupport]

/-- The joint exponent support of `f` is nonempty if and only if some `f i` is nonzero. -/
@[simp] theorem jointExponentSupport_nonempty_iff {f : α → MvPolynomial ι R} :
    (jointExponentSupport f).Nonempty ↔ ∃ i, f i ≠ 0 := by
  rw [← Set.ne_empty_iff_nonempty, ne_eq, jointExponentSupport_eq_empty_iff]
  push Not
  rfl

/-- Monotonicity of `MvPolynomial.jointExponentSupport` under pointwise support inclusion. -/
theorem jointExponentSupport_mono {S : Type*} [CommSemiring S] {f : α → MvPolynomial ι R}
    {g : α → MvPolynomial ι S} (h : ∀ i, (f i).support ⊆ (g i).support) :
    jointExponentSupport f ⊆ jointExponentSupport g :=
  Set.iUnion_mono fun i ↦ exponentSupport_mono_of_support_subset (h i)

/-- Reindexing invariance of `MvPolynomial.jointExponentSupport` along an equivalence
`e : β ≃ α`. -/
theorem jointExponentSupport_comp_equiv {β : Type*} (f : α → MvPolynomial ι R) (e : β ≃ α) :
    jointExponentSupport (f ∘ e) = jointExponentSupport f := by
  ext x
  simp only [mem_jointExponentSupport_iff, Function.comp_apply]
  exact ⟨fun ⟨b, hb⟩ ↦ ⟨e b, hb⟩, fun ⟨a, ha⟩ ↦ ⟨e.symm a, by simpa using ha⟩⟩

/-- For an empty index type, `MvPolynomial.jointExponentSupport f` is empty. -/
@[simp] theorem jointExponentSupport_empty [IsEmpty α] (f : α → MvPolynomial ι R) :
    jointExponentSupport f = ∅ := by
  ext x; simp

/-- For a singleton index type `[Unique α]`, `MvPolynomial.jointExponentSupport f` coincides with
`(f default).exponentSupport`. -/
@[simp] theorem jointExponentSupport_unique [Unique α] (f : α → MvPolynomial ι R) :
    jointExponentSupport f = (f default).exponentSupport := by
  ext x
  simp only [mem_jointExponentSupport_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ by rwa [Unique.eq_default i] at hi, fun h ↦ ⟨default, h⟩⟩

end JointExponentSupport

section JointNewtonPolytope

variable {ι α R : Type*} [CommSemiring R]

/-- The *joint Newton polytope* `Newt(f) = convexHull ℝ (⋃ i, (f i).exponentSupport)` of an indexed
family `f : α → MvPolynomial ι R` of multivariate polynomials. -/
def jointNewtonPolytope (f : α → MvPolynomial ι R) : Set (ι → ℝ) :=
  convexHull ℝ (jointExponentSupport f)

/-- Explicit defining formula for `MvPolynomial.jointNewtonPolytope`. -/
theorem jointNewtonPolytope_def (f : α → MvPolynomial ι R) :
    jointNewtonPolytope f = convexHull ℝ (jointExponentSupport f) := rfl

/-- The joint exponent support of `f` is contained in its joint Newton polytope. -/
theorem jointExponentSupport_subset_jointNewtonPolytope (f : α → MvPolynomial ι R) :
    jointExponentSupport f ⊆ jointNewtonPolytope f :=
  subset_convexHull ℝ (jointExponentSupport f)

/-- Each individual Newton polytope `(f i).newtonPolytope` is contained in
`jointNewtonPolytope f`. -/
theorem newtonPolytope_subset_jointNewtonPolytope (f : α → MvPolynomial ι R) (i : α) :
    (f i).newtonPolytope ⊆ jointNewtonPolytope f := by
  rw [newtonPolytope_def, jointNewtonPolytope_def]
  exact convexHull_mono (exponentSupport_subset_jointExponentSupport f i)

/-- For any `i : α` and `u ∈ (f i).support`, `exponentCast u` belongs to `jointNewtonPolytope f`. -/
theorem exponentCast_mem_jointNewtonPolytope {f : α → MvPolynomial ι R} {i : α} {u : ι →₀ ℕ}
    (hu : u ∈ (f i).support) :
    exponentCast u ∈ jointNewtonPolytope f :=
  jointExponentSupport_subset_jointNewtonPolytope f
    (exponentCast_mem_jointExponentSupport_iff.mpr ⟨i, hu⟩)

/-- The joint Newton polytope `jointNewtonPolytope f` is convex over `ℝ`. -/
theorem convex_jointNewtonPolytope (f : α → MvPolynomial ι R) :
    Convex ℝ (jointNewtonPolytope f) :=
  convex_convexHull ℝ (jointExponentSupport f)

/-- For a finite family `f : α → MvPolynomial ι R`, `jointNewtonPolytope f` is compact in the
product topology on `ι → ℝ`. -/
theorem isCompact_jointNewtonPolytope [Finite α] (f : α → MvPolynomial ι R) :
    IsCompact (jointNewtonPolytope f) :=
  (finite_jointExponentSupport f).isCompact_convexHull ℝ

/-- For a finite family `f : α → MvPolynomial ι R`, `jointNewtonPolytope f` is closed in the
product topology on `ι → ℝ`. -/
theorem isClosed_jointNewtonPolytope [Finite α] (f : α → MvPolynomial ι R) :
    IsClosed (jointNewtonPolytope f) :=
  (isCompact_jointNewtonPolytope f).isClosed

/-- The joint Newton polytope of `f` equals the convex hull of the union of the individual Newton
polytopes `(f i).newtonPolytope`. -/
theorem jointNewtonPolytope_eq_convexHull_iUnion_newtonPolytope (f : α → MvPolynomial ι R) :
    jointNewtonPolytope f = convexHull ℝ (⋃ i, (f i).newtonPolytope) := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [jointNewtonPolytope_def, jointExponentSupport_def]
    exact convexHull_mono (Set.iUnion_mono fun i ↦ subset_newtonPolytope (f i))
  · exact convexHull_min
      (Set.iUnion_subset fun i ↦ newtonPolytope_subset_jointNewtonPolytope f i)
      (convex_jointNewtonPolytope f)

/-- Convex containment characterization: a convex set `s ⊆ ι → ℝ` contains `jointNewtonPolytope f`
if and only if `s` contains every `(f i).exponentSupport`. -/
theorem jointNewtonPolytope_subset_iff {f : α → MvPolynomial ι R} {s : Set (ι → ℝ)}
    (hs : Convex ℝ s) :
    jointNewtonPolytope f ⊆ s ↔ ∀ i, (f i).exponentSupport ⊆ s := by
  constructor
  · intro h i
    exact (exponentSupport_subset_jointExponentSupport f i).trans
      ((jointExponentSupport_subset_jointNewtonPolytope f).trans h)
  · intro h
    rw [jointNewtonPolytope_def]
    exact convexHull_min (Set.iUnion_subset h) hs

/-- Monotonicity of `MvPolynomial.jointNewtonPolytope` under pointwise support inclusion. -/
theorem jointNewtonPolytope_mono {S : Type*} [CommSemiring S] {f : α → MvPolynomial ι R}
    {g : α → MvPolynomial ι S} (h : ∀ i, (f i).support ⊆ (g i).support) :
    jointNewtonPolytope f ⊆ jointNewtonPolytope g :=
  convexHull_mono (jointExponentSupport_mono h)

/-- Reindexing invariance of `MvPolynomial.jointNewtonPolytope` along an equivalence `e : β ≃ α`. -/
theorem jointNewtonPolytope_comp_equiv {β : Type*} (f : α → MvPolynomial ι R) (e : β ≃ α) :
    jointNewtonPolytope (f ∘ e) = jointNewtonPolytope f := by
  rw [jointNewtonPolytope_def, jointNewtonPolytope_def, jointExponentSupport_comp_equiv]

/-- For a singleton index type `[Unique α]`, `jointNewtonPolytope f` equals
`(f default).newtonPolytope`. -/
@[simp] theorem jointNewtonPolytope_unique [Unique α] (f : α → MvPolynomial ι R) :
    jointNewtonPolytope f = (f default).newtonPolytope := by
  rw [jointNewtonPolytope_def, jointExponentSupport_unique, newtonPolytope_def]

/-- For an empty index type `[IsEmpty α]`, `jointNewtonPolytope f` is empty. -/
@[simp] theorem jointNewtonPolytope_empty [IsEmpty α] (f : α → MvPolynomial ι R) :
    jointNewtonPolytope f = ∅ := by
  rw [jointNewtonPolytope_def, jointExponentSupport_empty, convexHull_empty]

/-- The zero family has empty joint Newton polytope. -/
@[simp, grind =] theorem jointNewtonPolytope_zero :
    jointNewtonPolytope (0 : α → MvPolynomial ι R) = ∅ := by
  rw [jointNewtonPolytope_def, jointExponentSupport_zero, convexHull_empty]

/-- The joint Newton polytope of `f` is empty if and only if every `f i` is zero. -/
@[simp, grind =] theorem jointNewtonPolytope_eq_empty_iff {f : α → MvPolynomial ι R} :
    jointNewtonPolytope f = ∅ ↔ ∀ i, f i = 0 := by
  rw [jointNewtonPolytope_def, convexHull_eq_empty, jointExponentSupport_eq_empty_iff]

/-- The joint Newton polytope of `f` is nonempty if and only if some `f i` is nonzero. -/
@[simp] theorem jointNewtonPolytope_nonempty_iff {f : α → MvPolynomial ι R} :
    (jointNewtonPolytope f).Nonempty ↔ ∃ i, f i ≠ 0 := by
  rw [jointNewtonPolytope_def, convexHull_nonempty_iff, jointExponentSupport_nonempty_iff]

/-- Every point of `jointNewtonPolytope f` lies in the nonnegative orthant of `ι → ℝ`. -/
theorem nonneg_of_mem_jointNewtonPolytope {f : α → MvPolynomial ι R} {x : ι → ℝ}
    (hx : x ∈ jointNewtonPolytope f) (k : ι) :
    0 ≤ x k := by
  have hconv : Convex ℝ {y : ι → ℝ | 0 ≤ y k} := fun a ha b hb s t hs ht _ ↦
    add_nonneg (mul_nonneg hs ha) (mul_nonneg ht hb)
  refine (jointNewtonPolytope_subset_iff hconv).mpr (fun i y hy ↦ ?_) hx
  rcases mem_exponentSupport_iff.mp hy with ⟨u, _, rfl⟩
  exact exponentCast_nonneg u k

/-- The Newton polytope of any finite `R`-linear combination `∑ i ∈ s, C (c i) * f i` is contained
in `jointNewtonPolytope f`. -/
theorem jointNewtonPolytope_linearComb_subset (f : α → MvPolynomial ι R) (c : α → R)
    (s : Finset α) :
    (∑ i ∈ s, C (c i) * f i).newtonPolytope ⊆ jointNewtonPolytope f := by
  rw [newtonPolytope_def, jointNewtonPolytope_def]
  refine convexHull_mono ?_
  intro x hx
  rcases mem_exponentSupport_iff.mp hx with ⟨u, hu, rfl⟩
  rw [mem_support_iff, coeff_sum] at hu
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  rw [coeff_C_mul] at hi
  exact exponentCast_mem_jointExponentSupport_iff.mpr
    ⟨i, mem_support_iff.mpr (right_ne_zero_of_mul hi)⟩

end JointNewtonPolytope

/-! ### Nonnegative lattice points and dilation containment -/

section NonnegLatticePoints

variable {ι : Type*}

/-- The set of nonnegative integer exponent vectors `u : ι →₀ ℕ` whose real image `exponentCast u`
lies in `P ⊆ ι → ℝ`. -/
def nonnegLatticePoints (P : Set (ι → ℝ)) : Set (ι →₀ ℕ) :=
  {u | exponentCast u ∈ P}

/-- Explicit defining formula for `MvPolynomial.nonnegLatticePoints`. -/
theorem nonnegLatticePoints_def (P : Set (ι → ℝ)) :
    nonnegLatticePoints P = {u | exponentCast u ∈ P} := rfl

/-- Membership characterization for `MvPolynomial.nonnegLatticePoints`. -/
@[simp, grind =] theorem mem_nonnegLatticePoints_iff {P : Set (ι → ℝ)} {u : ι →₀ ℕ} :
    u ∈ nonnegLatticePoints P ↔ exponentCast u ∈ P := Iff.rfl

/-- Monotonicity of `MvPolynomial.nonnegLatticePoints` with respect to set inclusion. -/
theorem nonnegLatticePoints_mono {P Q : Set (ι → ℝ)} (h : P ⊆ Q) :
    nonnegLatticePoints P ⊆ nonnegLatticePoints Q := fun _ hu ↦ h hu

/-- The empty set contains no nonnegative lattice points. -/
@[simp, grind =] theorem nonnegLatticePoints_empty :
    nonnegLatticePoints (∅ : Set (ι → ℝ)) = ∅ := rfl

/-- For any family `f : α → MvPolynomial ι R` and index `i : α`, `(f i).support` is contained in
`nonnegLatticePoints (jointNewtonPolytope f)`. -/
theorem support_subset_nonnegLatticePoints_jointNewtonPolytope {α R : Type*} [CommSemiring R]
    (f : α → MvPolynomial ι R) (i : α) :
    ((f i).support : Set (ι →₀ ℕ)) ⊆ nonnegLatticePoints (jointNewtonPolytope f) :=
  fun _ hu ↦ exponentCast_mem_jointNewtonPolytope hu

end NonnegLatticePoints

section DilationContainment

/-- Containment of a joint Newton polytope inside a dilation `c • Q` of a convex set `Q` is
equivalent to containment of all cast support exponents of the family. -/
theorem jointNewtonPolytope_subset_smul_iff {ι α R : Type*} [CommSemiring R]
    {f : α → MvPolynomial ι R} {Q : Set (ι → ℝ)} (hQ : Convex ℝ Q) (c : ℝ) :
    jointNewtonPolytope f ⊆ c • Q ↔ ∀ i, ∀ u ∈ (f i).support, exponentCast u ∈ c • Q := by
  rw [jointNewtonPolytope_subset_iff (hQ.smul c)]
  constructor
  · intro h i u hu
    exact h i (exponentCast_mem_exponentSupport_iff.mpr hu)
  · intro h i x hx
    rcases mem_exponentSupport_iff.mp hx with ⟨u, hu, rfl⟩
    exact h i u hu

end DilationContainment

/-! ### Integer lattice vectors and lattice polytopes -/

section LatticePolytope

variable {ι : Type*}

/-- Coordinatewise cast sending an integer vector `z : ι → ℤ` to the real vector
`fun i ↦ (z i : ℝ)` in `ι → ℝ`. -/
def intCastVec (z : ι → ℤ) : ι → ℝ := fun i ↦ (z i : ℝ)

/-- Explicit defining formula for `MvPolynomial.intCastVec`. -/
theorem intCastVec_def (z : ι → ℤ) : intCastVec z = fun i ↦ (z i : ℝ) := rfl

/-- Coordinate evaluation formula for `MvPolynomial.intCastVec`. -/
@[simp, grind =] theorem intCastVec_apply (z : ι → ℤ) (i : ι) : intCastVec z i = (z i : ℝ) := rfl

/-- `MvPolynomial.intCastVec` sends `0` to `0`. -/
@[simp, grind =] theorem intCastVec_zero : intCastVec (0 : ι → ℤ) = 0 := by
  ext i; simp

/-- `MvPolynomial.intCastVec` is additive. -/
@[simp, grind =] theorem intCastVec_add (z w : ι → ℤ) :
    intCastVec (z + w) = intCastVec z + intCastVec w := by
  ext i; simp

/-- `MvPolynomial.intCastVec` commutes with negation. -/
@[simp, grind =] theorem intCastVec_neg (z : ι → ℤ) :
    intCastVec (-z) = -intCastVec z := by
  ext i; simp

/-- `MvPolynomial.intCastVec` commutes with subtraction. -/
@[simp, grind =] theorem intCastVec_sub (z w : ι → ℤ) :
    intCastVec (z - w) = intCastVec z - intCastVec w := by
  ext i; simp

/-- `MvPolynomial.intCastVec` is injective. -/
theorem intCastVec_injective : Function.Injective (@intCastVec ι) := by
  intro z w hzw
  ext i
  exact Int.cast_injective (congrFun hzw i)

/-- Injectivity equivalence for `MvPolynomial.intCastVec`. -/
@[simp, grind =] theorem intCastVec_inj {z w : ι → ℤ} :
    intCastVec z = intCastVec w ↔ z = w := intCastVec_injective.eq_iff

/-- Every nonnegative exponent vector cast `exponentCast u` is the `intCastVec` image of
`fun i ↦ (u i : ℤ)`. -/
theorem exponentCast_eq_intCastVec (u : ι →₀ ℕ) :
    exponentCast u = intCastVec (fun i ↦ (u i : ℤ)) := by
  ext i; simp

/-- A subset `Q ⊆ ι → ℝ` is a *lattice polytope* if it is the real convex hull of the image of a
finite set `S : Finset (ι → ℤ)` under `MvPolynomial.intCastVec`. -/
def IsLatticePolytope (Q : Set (ι → ℝ)) : Prop :=
  ∃ S : Finset (ι → ℤ), Q = convexHull ℝ (intCastVec '' (S : Set (ι → ℤ)))

/-- Explicit defining equivalence for `MvPolynomial.IsLatticePolytope`. -/
theorem isLatticePolytope_def (Q : Set (ι → ℝ)) :
    IsLatticePolytope Q ↔
      ∃ S : Finset (ι → ℤ), Q = convexHull ℝ (intCastVec '' (S : Set (ι → ℤ))) :=
  Iff.rfl

/-- The convex hull of the `intCastVec` image of any finite integer set is a lattice polytope. -/
theorem isLatticePolytope_convexHull (S : Finset (ι → ℤ)) :
    IsLatticePolytope (convexHull ℝ (intCastVec '' (S : Set (ι → ℤ)))) := ⟨S, rfl⟩

/-- Every lattice polytope is convex over `ℝ`. -/
theorem IsLatticePolytope.convex {Q : Set (ι → ℝ)} (hQ : IsLatticePolytope Q) : Convex ℝ Q := by
  rcases hQ with ⟨S, rfl⟩
  exact convex_convexHull ℝ _

/-- Every lattice polytope is compact in the product topology on `ι → ℝ`. -/
theorem IsLatticePolytope.isCompact {Q : Set (ι → ℝ)} (hQ : IsLatticePolytope Q) : IsCompact Q := by
  rcases hQ with ⟨S, rfl⟩
  exact (S.finite_toSet.image intCastVec).isCompact_convexHull ℝ

/-- Every lattice polytope is closed in the product topology on `ι → ℝ`. -/
theorem IsLatticePolytope.isClosed {Q : Set (ι → ℝ)} (hQ : IsLatticePolytope Q) : IsClosed Q :=
  hQ.isCompact.isClosed

/-- The empty set is a lattice polytope. -/
theorem isLatticePolytope_empty : IsLatticePolytope (∅ : Set (ι → ℝ)) :=
  ⟨∅, by simp⟩

/-- Natural-number dilation preserves `MvPolynomial.IsLatticePolytope`. -/
theorem IsLatticePolytope.nsmul {Q : Set (ι → ℝ)} (hQ : IsLatticePolytope Q) (d : ℕ) :
    IsLatticePolytope ((d : ℝ) • Q) := by
  classical
  rcases hQ with ⟨S, rfl⟩
  refine ⟨S.image (fun z i ↦ (d : ℤ) * z i), ?_⟩
  rw [← convexHull_smul]
  congr 1
  ext x
  simp only [Set.mem_smul_set, Set.mem_image, Finset.mem_coe, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨fun i ↦ (d : ℤ) * z i, ⟨z, hz, rfl⟩, ?_⟩
    ext i; simp
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨intCastVec z, ⟨z, hz, rfl⟩, ?_⟩
    ext i; simp

/-- The joint Newton polytope of any finite polynomial family is a lattice polytope. -/
theorem isLatticePolytope_jointNewtonPolytope {α R : Type*} [CommSemiring R] [Finite α]
    (f : α → MvPolynomial ι R) :
    IsLatticePolytope (jointNewtonPolytope f) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  refine ⟨Finset.univ.biUnion fun i ↦ (f i).support.image (fun u k ↦ (u k : ℤ)), ?_⟩
  rw [jointNewtonPolytope_def]
  congr 1
  ext x
  simp only [mem_jointExponentSupport_iff, mem_exponentSupport_iff, Set.mem_image, Finset.mem_coe,
    Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨i, u, hu, rfl⟩
    exact ⟨fun k ↦ (u k : ℤ), ⟨i, u, hu, rfl⟩, (exponentCast_eq_intCastVec u).symm⟩
  · rintro ⟨_, ⟨i, u, hu, rfl⟩, rfl⟩
    exact ⟨i, u, hu, exponentCast_eq_intCastVec u⟩

/-- The Newton polytope of any multivariate polynomial is a lattice polytope. -/
theorem isLatticePolytope_newtonPolytope {R : Type*} [CommSemiring R] (f : MvPolynomial ι R) :
    IsLatticePolytope f.newtonPolytope := by
  simpa using isLatticePolytope_jointNewtonPolytope (fun _ : Unit ↦ f)

/-- Every extreme point of a lattice polytope is an integer lattice vector in the range of
`MvPolynomial.intCastVec`. -/
theorem IsLatticePolytope.extremePoints_subset_range_intCastVec {Q : Set (ι → ℝ)}
    (hQ : IsLatticePolytope Q) :
    Q.extremePoints ℝ ⊆ Set.range intCastVec := by
  rcases hQ with ⟨S, rfl⟩
  intro v hv
  rcases extremePoints_convexHull_subset hv with ⟨z, _, rfl⟩
  exact ⟨z, rfl⟩

end LatticePolytope

/-! ### Extreme-point criteria and homothety indivisibility -/

section HomothetyIndivisibility

/-- Any point `v ∈ P` at which a real linear functional `L : E →ₗ[ℝ] ℝ` attains a strict maximum
over `P` is an extreme point of `P`. -/
theorem mem_extremePoints_of_strict_max {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P : Set E} {v : E} (L : E →ₗ[ℝ] ℝ) (hv : v ∈ P) (hmax : ∀ x ∈ P, x ≠ v → L x < L v) :
    v ∈ P.extremePoints ℝ := by
  refine ⟨hv, ?_⟩
  rintro x hx y hy ⟨a, b, ha, hb, hab, hxy⟩
  have hle : ∀ z ∈ P, L z ≤ L v := fun z hz ↦ by
    by_cases hzv : z = v
    · subst hzv; exact le_rfl
    · exact (hmax z hz hzv).le
  have hL : a * L x + b * L y = L v := by
    have := congrArg L hxy
    simpa [map_add, map_smul, smul_eq_mul] using this
  by_contra hne
  have h1 : a * L x < a * L v := mul_lt_mul_of_pos_left (hmax x hx hne) ha
  have h2 : b * L y ≤ b * L v := mul_le_mul_of_nonneg_left (hle y hy) hb.le
  have hlt : a * L x + b * L y < (a + b) * L v := by linarith
  rw [hab, one_mul, hL] at hlt
  exact lt_irrefl _ hlt

/-- Any point `v ∈ P` at which a real linear functional `L : E →ₗ[ℝ] ℝ` attains a strict minimum
over `P` is an extreme point of `P`. -/
theorem mem_extremePoints_of_strict_min {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P : Set E} {v : E} (L : E →ₗ[ℝ] ℝ) (hv : v ∈ P) (hmin : ∀ x ∈ P, x ≠ v → L v < L x) :
    v ∈ P.extremePoints ℝ :=
  mem_extremePoints_of_strict_max (-L) hv fun x hx hne ↦ by
    simpa using neg_lt_neg (hmin x hx hne)

/-- Nonzero real scalar multiplication commutes with `Set.extremePoints ℝ`. -/
theorem extremePoints_smul_of_ne_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {c : ℝ} (hc : c ≠ 0) (P : Set E) :
    (c • P).extremePoints ℝ = c • P.extremePoints ℝ := by
  let e : E ≃ₗ[ℝ] E := LinearEquiv.smulOfUnit (Units.mk0 c hc)
  have he_apply : ∀ y : E, e y = c • y := fun _ ↦ rfl
  have he : ∀ S : Set E, e '' S = c • S := fun S ↦ by
    ext x; simp [he_apply, Set.mem_smul_set]
  rw [← he P, ← he (P.extremePoints ℝ), image_extremePoints e P]

/-- Every extreme point of a nonzero natural dilation `(d : ℝ) • Q` of a lattice polytope `Q` has
all coordinates divisible by `d` as integer multiples. -/
theorem exists_intCastVec_of_mem_extremePoints_nsmul {ι : Type*} {P Q : Set (ι → ℝ)} {d : ℕ}
    (hQ : IsLatticePolytope Q) (hd : d ≠ 0) (hP : P = (d : ℝ) • Q) {v : ι → ℝ}
    (hv : v ∈ P.extremePoints ℝ) :
    ∃ z : ι → ℤ, v = fun i ↦ (d : ℝ) * (z i : ℝ) := by
  rw [hP, extremePoints_smul_of_ne_zero (Nat.cast_ne_zero.mpr hd)] at hv
  rcases Set.mem_smul_set.mp hv with ⟨w, hw, rfl⟩
  rcases hQ.extremePoints_subset_range_intCastVec hw with ⟨z, rfl⟩
  exact ⟨z, funext fun i ↦ by simp⟩

/-- **Homothety indivisibility criterion**: if an extreme point `exponentCast u` of `P ⊆ ι → ℝ` has
a coordinate `u i` not divisible by `d : ℕ`, then `P` is not equal to `(d : ℝ) • Q` for any lattice
polytope `Q`. -/
theorem not_eq_nsmul_latticePolytope_of_extremePoint {ι : Type*} {P : Set (ι → ℝ)}
    {u : ι →₀ ℕ} {d : ℕ} (hu : exponentCast u ∈ P.extremePoints ℝ) (hndiv : ∃ i, ¬ d ∣ u i) :
    ¬ ∃ Q : Set (ι → ℝ), IsLatticePolytope Q ∧ P = (d : ℝ) • Q := by
  rintro ⟨Q, hQ, hP⟩
  rcases hndiv with ⟨i, hi⟩
  by_cases hd : d = 0
  · subst hd
    rw [Nat.cast_zero] at hP
    rcases Set.mem_smul_set.mp (hP ▸ extremePoints_subset hu) with ⟨w, _, hw⟩
    have hui : (u i : ℝ) = 0 := by simpa using (congrFun hw i).symm
    have hu0 : u i = 0 := Nat.cast_eq_zero.mp hui
    rw [hu0] at hi
    exact hi (dvd_zero 0)
  · obtain ⟨z, hz⟩ := exists_intCastVec_of_mem_extremePoints_nsmul hQ hd hP hu
    have hcoord : ((u i : ℤ) : ℝ) = (((d : ℤ) * z i : ℤ) : ℝ) := by
      push_cast; simpa using congrFun hz i
    exact hi (Int.ofNat_dvd.mp ⟨z i, Int.cast_injective hcoord⟩)

/-- **Indivisibility corollary for `d ≥ 2`**: if an extreme point `exponentCast u` of `P ⊆ ι → ℝ`
has some coordinate `u i = 1`, then `P` is not equal to `(d : ℝ) • Q` for any lattice polytope `Q`
and any `d ≥ 2`. -/
theorem not_eq_nsmul_latticePolytope_of_extremePoint_eq_one {ι : Type*} {P : Set (ι → ℝ)}
    {u : ι →₀ ℕ} (hu : exponentCast u ∈ P.extremePoints ℝ) (hone : ∃ i, u i = 1)
    {d : ℕ} (hd : 2 ≤ d) :
    ¬ ∃ Q : Set (ι → ℝ), IsLatticePolytope Q ∧ P = (d : ℝ) • Q := by
  rcases hone with ⟨i, hi⟩
  refine not_eq_nsmul_latticePolytope_of_extremePoint hu ⟨i, ?_⟩
  rw [hi, Nat.dvd_one]
  omega

end HomothetyIndivisibility

/-! ### Nontrivial witnesses over `ℤ[X₀, X₁]` -/

section Witnesses

private lemma exponentCast_single_fin2 (j : Fin 2) (k : ℕ) :
    exponentCast (Finsupp.single j k) =
      if j = 0 then ![(k : ℝ), 0] else ![0, (k : ℝ)] := by
  fin_cases j <;> ext i <;> fin_cases i <;> simp

private lemma exponentSupport_one_add_X (j : Fin 2) :
    (1 + X j : MvPolynomial (Fin 2) ℤ).exponentSupport =
      {![(0 : ℝ), 0], exponentCast (Finsupp.single j 1)} := by
  have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single j 1 := by
    intro h; have hj := Finsupp.ext_iff.mp h j; simp at hj
  have hsupp : (1 + X j : MvPolynomial (Fin 2) ℤ).support = {0, Finsupp.single j 1} := by
    ext u
    by_cases h0 : u = 0
    · subst h0; simp [coeff_X, hne]
    · by_cases h1 : u = Finsupp.single j 1
      · subst h1; simp [coeff_one, coeff_X]
      · simp [coeff_one, coeff_X, h0, h1]
  rw [exponentSupport_def, hsupp]
  ext x
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff, exponentCast_zero]
  have hz : (0 : Fin 2 → ℝ) = ![(0 : ℝ), 0] := by ext k; fin_cases k <;> simp
  rw [hz]

/-- Positive witness over `ℤ[X₀, X₁]`: the polynomial pair `(1 + X₀, 1 + X₁)` has joint Newton
polytope equal to the unit simplex `conv{(0, 0), (1, 0), (0, 1)}`, which is not `(d : ℝ) • Q` for
any lattice polytope `Q` and any `d ≥ 2`. -/
theorem exists_jointNewtonPolytope_indivisible_int :
    ∃ f : Fin 2 → MvPolynomial (Fin 2) ℤ,
      jointNewtonPolytope f = convexHull ℝ ({![(0 : ℝ), 0], ![1, 0], ![0, 1]} : Set (Fin 2 → ℝ)) ∧
        ∀ d : ℕ, 2 ≤ d → ¬ ∃ Q : Set (Fin 2 → ℝ),
          IsLatticePolytope Q ∧ jointNewtonPolytope f = (d : ℝ) • Q := by
  let f : Fin 2 → MvPolynomial (Fin 2) ℤ := ![1 + X 0, 1 + X 1]
  let V : Set (Fin 2 → ℝ) := {![(0 : ℝ), 0], ![1, 0], ![0, 1]}
  have hsupp : jointExponentSupport f = V := by
    ext x
    simp only [V, mem_jointExponentSupport_iff, Fin.exists_fin_two, f, Matrix.cons_val_zero,
      Matrix.cons_val_one, exponentSupport_one_add_X, exponentCast_single_fin2, ↓reduceIte,
      Fin.one_eq_zero_iff, Nat.reduceEqDiff, Nat.cast_one, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    tauto
  have hpoly : jointNewtonPolytope f = convexHull ℝ V := by rw [jointNewtonPolytope_def, hsupp]
  refine ⟨f, hpoly, fun d hd ↦ ?_⟩
  have hext :
      exponentCast (Finsupp.single (0 : Fin 2) 1) ∈ (jointNewtonPolytope f).extremePoints ℝ := by
    have hv_eq : exponentCast (Finsupp.single (0 : Fin 2) 1) = (![(1 : ℝ), 0] : Fin 2 → ℝ) := by
      simpa using exponentCast_single_fin2 0 1
    rw [hpoly, hv_eq]
    refine TauCeti.mem_extremePoints_convexHull_of_strict_max (by simp [V])
      (LinearMap.proj (0 : Fin 2)) fun x hx hne ↦ ?_
    simp only [V, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · exact absurd rfl hne
    · norm_num
  exact not_eq_nsmul_latticePolytope_of_extremePoint_eq_one hext ⟨0, by simp⟩ hd

/-- Dilation witness over `ℤ[X₀, X₁]`: the polynomial triple `(1, X₀^2, X₁^2)` has joint Newton
polytope equal to `(2 : ℝ) • Q`, where `Q = conv{(0, 0), (1, 0), (0, 1)}` is a lattice polytope. -/
theorem exists_jointNewtonPolytope_dilation_int :
    ∃ g : Fin 3 → MvPolynomial (Fin 2) ℤ, ∃ Q : Set (Fin 2 → ℝ),
      IsLatticePolytope Q ∧
        Q = convexHull ℝ ({![(0 : ℝ), 0], ![1, 0], ![0, 1]} : Set (Fin 2 → ℝ)) ∧
        jointNewtonPolytope g = (2 : ℝ) • Q := by
  let g : Fin 3 → MvPolynomial (Fin 2) ℤ := ![1, X 0 ^ 2, X 1 ^ 2]
  let S : Finset (Fin 2 → ℤ) := {![0, 0], ![1, 0], ![0, 1]}
  let V : Set (Fin 2 → ℝ) := {![(0 : ℝ), 0], ![1, 0], ![0, 1]}
  let Q : Set (Fin 2 → ℝ) := convexHull ℝ V
  have hQ_lat : IsLatticePolytope Q := by
    refine ⟨S, ?_⟩
    change convexHull ℝ V = _
    congr 1; ext x
    simp only [S, V, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
      Set.image_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    have h0 : intCastVec (![(0 : ℤ), 0]) = ![(0 : ℝ), 0] := by ext k; fin_cases k <;> simp
    have h1 : intCastVec (![(1 : ℤ), 0]) = ![(1 : ℝ), 0] := by ext k; fin_cases k <;> simp
    have h2 : intCastVec (![(0 : ℤ), 1]) = ![(0 : ℝ), 1] := by ext k; fin_cases k <;> simp
    rw [h0, h1, h2]
  have hXsq : ∀ j : Fin 2,
      (X j ^ 2 : MvPolynomial (Fin 2) ℤ).exponentSupport = {exponentCast (Finsupp.single j 2)} :=
    fun j ↦ by rw [X_pow_eq_monomial, exponentSupport_monomial_of_ne_zero _ one_ne_zero]
  have hsupp : jointExponentSupport g = (2 : ℝ) • V := by
    have h0 : (2 : ℝ) • ![(0 : ℝ), 0] = (0 : Fin 2 → ℝ) := by ext k; fin_cases k <;> norm_num
    have h1 : (2 : ℝ) • ![(1 : ℝ), 0] = ![(2 : ℝ), 0] := by ext k; fin_cases k <;> norm_num
    have h2 : (2 : ℝ) • ![(0 : ℝ), 1] = ![(0 : ℝ), 2] := by ext k; fin_cases k <;> norm_num
    ext x
    simp only [V, mem_jointExponentSupport_iff, Fin.exists_fin_succ, Fin.isValue, g,
      Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff, or_false,
      exponentSupport_one, hXsq, exponentCast_single_fin2, ↓reduceIte, Fin.one_eq_zero_iff,
      Nat.reduceEqDiff, Nat.cast_ofNat, Set.mem_smul_set, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨![0, 0], Or.inl rfl, h0⟩
      · exact ⟨![1, 0], Or.inr (Or.inl rfl), h1⟩
      · exact ⟨![0, 1], Or.inr (Or.inr rfl), h2⟩
    · rintro ⟨_, rfl | rfl | rfl, rfl⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
  refine ⟨g, Q, hQ_lat, rfl, ?_⟩
  rw [jointNewtonPolytope_def, hsupp, convexHull_smul]

/-- Negative witness for `MvPolynomial.IsLatticePolytope`: the singleton `{![1 / 2, 0]}` in
`Fin 2 → ℝ` is nonempty and is not a lattice polytope. -/
theorem exists_not_isLatticePolytope :
    ∃ P : Set (Fin 2 → ℝ), P.Nonempty ∧ ¬ IsLatticePolytope P := by
  let v : Fin 2 → ℝ := ![(1 / 2 : ℝ), 0]
  refine ⟨{v}, Set.singleton_nonempty v, fun hlat ↦ ?_⟩
  have hv : v ∈ ({v} : Set (Fin 2 → ℝ)).extremePoints ℝ := by
    rw [extremePoints_singleton]; exact Set.mem_singleton v
  rcases hlat.extremePoints_subset_range_intCastVec hv with ⟨z, hz⟩
  have h0 : (z 0 : ℝ) = 1 / 2 := by simpa [v] using congrFun hz 0
  have h2 : ((2 * z 0 : ℤ) : ℝ) = (1 : ℤ) := by push_cast; linarith
  have hint : 2 * z 0 = 1 := Int.cast_injective h2
  omega

end Witnesses

end MvPolynomial
