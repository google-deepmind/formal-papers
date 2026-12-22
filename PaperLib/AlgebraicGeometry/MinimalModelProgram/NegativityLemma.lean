module

public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Exceptional Intersection Forms, Kollár–Mori's Negativity Lemma, and Inverse Nonpositivity

In birational algebraic geometry, the intersection pairing on the exceptional prime divisors of a
proper birational contraction (after slicing by general base-ample hyperplanes in dimension greater
than two) is symmetric, has nonnegative off-diagonal entries because distinct prime divisors meet
properly, and is negative definite on the exceptional subspace. Consequently, any divisor whose
pushforward is effective and whose negative is relatively nef along the exceptional locus must
already be effective upstairs, and over any linearly ordered field the negated exceptional
intersection matrix is invertible with an entrywise nonpositive inverse.

This module develops off-diagonally nonnegative bilinear intersection forms on finitely supported
divisor groups `ι →₀ R` over commutative rings and linearly ordered commutative rings, establishes
the orthogonal lattice sign decomposition and Kollár–Mori's negativity lemma together with its
strict connectedness dichotomy, proves invertibility, entrywise inverse nonpositivity, and unique
finite principal subsystem solvability over linearly ordered fields, and separates negative-definite
Du Val $A_2$ configurations from indefinite hyperbolic blowup lattices:

1. **Bilinear intersection form (`Matrix.finsuppBilin`)**: for `ι: Type*` and `[CommRing R]`, we
   construct `A.finsuppBilin: (ι →₀ R) →ₗ[R] (ι →₀ R) →ₗ[R] R` sending `(x, y)` to
   `∑_{i ∈ supp(x)} ∑_{j ∈ supp(y)} x_i A_{i,j} y_j`, with basis evaluations, relative and global
   symmetry, scalar-extension functoriality, and `[Fintype ι]` `mulVec` compatibility.
2. **Off-diagonal nonnegativity, relative negative definiteness, and connectivity**: we define
   `Matrix.IsOffDiagNonneg`, `Matrix.IsNegDefOn`, and `Matrix.IntersectionConnectedIn`, proving
   submatrix restriction, monotonicity, negative diagonal entries, equivalence with `(-A).PosDef`,
   and symmetry of intersection connectivity on negative-definite subsets.
3. **Sign decomposition and cross-pairing**: using `x⁺` and
   `x⁻` on `ι →₀ R`, we characterize supports, prove support disjointness, and establish
   `0 ≤ A.finsuppBilin x⁺ x⁻` and `0 ≤ A.finsuppBilin x⁻ x⁺` under `A.IsOffDiagNonneg`.
4. **Kollár–Mori Negativity Lemma and strict dichotomy**:
   over any strictly ordered commutative ring, we prove
   effectivity from relative antinefness, antieffectivity from relative nefness, vanishing
   propagation along positive intersections, and the all-zero or strictly-positive dichotomy on
   connected components.
5. **Invertibility, inverse nonpositivity, and finite principal solver
**: over any linearly ordered field `𝕜`, we prove
   `A.mulVec` injectivity, `IsUnit A`, `A.det ≠ 0`, `(A⁻¹) i j ≤ 0`, `(A⁻¹) i i < 0`, strict
   negativity `(A⁻¹) i j < 0` on intersection-connected components, `0 ≤ A⁻¹ *ᵥ b` for `b ≤ 0`, and
   `IsNegDefOn.existsUnique_supported_finsuppBilin_eq` on arbitrary index sets.
6. **Du Val $A_2$ chain versus indefinite blowup lattice
**: on `Fin 2`, we construct `Matrix.duValA2Matrix` and
   `Matrix.blowupHyperbolicMatrix`, evaluate exact inverse entries `-2/3` and `-1/3`, exhibit
   `D = -Finsupp.single 0 1` where effectivity fails without global negative definiteness, and
   record `[Nontrivial]` witnesses over `ℚ` and `ℝ`.

## Main declarations

- `Matrix.finsuppBilin`, `Matrix.finsuppBilin_single_single`, `Matrix.finsuppBilin_single_right`,
  `Matrix.finsuppBilin_comm_of_symmOn`, `Matrix.map_finsuppBilin`,
  `Matrix.finsuppBilin_equivFunOnFinite_symm_eq_dotProduct_mulVec`.
- `Matrix.IsOffDiagNonneg`, `Matrix.IsNegDefOn`, `Matrix.isNegDefOn_univ_iff_neg_posDef`,
  `Matrix.IntersectionConnectedIn`.
- `Matrix.mem_support_posPart_iff`, `Matrix.mem_support_negPart_iff`,
  `Matrix.disjoint_support_posPart_negPart`, `Matrix.finsuppBilin_nonneg_of_disjoint_support`,
  `Matrix.IsOffDiagNonneg.finsuppBilin_posPart_negPart_nonneg`.
- `Matrix.IsNegDefOn.nonneg_of_finsuppBilin_single_nonpos`,
  `Matrix.IsNegDefOn.nonpos_of_finsuppBilin_single_nonneg`,
  `Matrix.IsNegDefOn.apply_eq_zero_of_intersectionConnectedIn`,
  `Matrix.IsNegDefOn.forall_eq_zero_or_forall_pos_on`.
- `Matrix.IsNegDefOn.mulVec_injective`, `Matrix.IsNegDefOn.det_ne_zero`, `Matrix.IsNegDefOn.isUnit`,
  `Matrix.IsNegDefOn.inv_apply_nonpos`, `Matrix.IsNegDefOn.inv_diag_neg`,
  `Matrix.IsNegDefOn.inv_apply_neg_of_intersectionConnectedIn`,
  `Matrix.IsNegDefOn.mulVec_inv_nonneg_of_nonpos`,
  `Matrix.IsNegDefOn.existsUnique_supported_finsuppBilin_eq`.
- `Matrix.duValA2Matrix`, `Matrix.inv_duValA2Matrix`, `Matrix.blowupHyperbolicMatrix`,
  `Matrix.not_nonneg_blowupHyperbolic_counterexample`.
-/

@[expose] public section

open scoped Lattice

namespace Matrix

/-! ### Part 1: Finitely Supported Bilinear Intersection Form -/

section BilinForm

variable {ι R : Type*} [CommRing R]

/-- The $R$-bilinear intersection pairing $\langle x, y \rangle_A = \sum_{i \in \mathrm{supp}(x)}
\sum_{j \in \mathrm{supp}(y)} x_i A_{i,j} y_j$ on finitely supported functions `ι →₀ R` associated
to a matrix `A : Matrix ι ι R`. -/
noncomputable def finsuppBilin (A : Matrix ι ι R) :
    (ι →₀ R) →ₗ[R] (ι →₀ R) →ₗ[R] R :=
  LinearMap.mk₂ R (fun x y ↦ x.sum fun i xi ↦ y.sum fun j yj ↦ xi * A i j * yj)
    (fun x₁ x₂ y ↦ by
      rw [Finsupp.sum_add_index']
      · intro i; simp
      · intro a a₁ a₂; simp only [add_mul, Finsupp.sum_add])
    (fun c x y ↦ by
      rw [Finsupp.sum_smul_index', smul_eq_mul, Finsupp.mul_sum]
      · refine Finsupp.sum_congr fun i _ ↦ ?_
        rw [Finsupp.mul_sum]
        exact Finsupp.sum_congr fun _ _ ↦ by simp only [smul_eq_mul, mul_assoc]
      · intro i; simp)
    (fun x y₁ y₂ ↦ by
      rw [← Finsupp.sum_add]
      refine Finsupp.sum_congr fun i _ ↦ ?_
      rw [Finsupp.sum_add_index']
      · intro j; simp
      · intro j b₁ b₂; ring)
    (fun c x y ↦ by
      rw [smul_eq_mul, Finsupp.mul_sum]
      refine Finsupp.sum_congr fun i _ ↦ ?_
      rw [Finsupp.sum_smul_index', Finsupp.mul_sum]
      · exact Finsupp.sum_congr fun _ _ ↦ by simp only [smul_eq_mul]; ring
      · intro j; simp)

/-- Explicit double-sum evaluation formula for `Matrix.finsuppBilin`. -/
theorem finsuppBilin_apply (A : Matrix ι ι R) (x y : ι →₀ R) :
    A.finsuppBilin x y = x.sum fun i xi ↦ y.sum fun j yj ↦ xi * A i j * yj := rfl

/-- Evaluating `Matrix.finsuppBilin` on two standard basis elements `Finsupp.single`. -/
@[simp, grind =]
theorem finsuppBilin_single_single (A : Matrix ι ι R) (i j : ι) (a b : R) :
    A.finsuppBilin (Finsupp.single i a) (Finsupp.single j b) = a * A i j * b := by
  rw [finsuppBilin_apply, Finsupp.sum_single_index, Finsupp.sum_single_index] <;> simp

/-- Pairing `x : ι →₀ R` on the right with `Finsupp.single i 1` evaluates
$\sum_{j \in \mathrm{supp}(x)} x_j A_{j,i}$. -/
theorem finsuppBilin_single_right (A : Matrix ι ι R) (x : ι →₀ R) (i : ι) :
    A.finsuppBilin x (Finsupp.single i 1) = x.sum fun j xj ↦ xj * A j i := by
  rw [finsuppBilin_apply]
  exact Finsupp.sum_congr fun j _ ↦ by rw [Finsupp.sum_single_index] <;> simp

/-- Pairing `y : ι →₀ R` on the left with `Finsupp.single i 1` evaluates
$\sum_{j \in \mathrm{supp}(y)} A_{i,j} y_j$. -/
theorem finsuppBilin_single_left (A : Matrix ι ι R) (i : ι) (y : ι →₀ R) :
    A.finsuppBilin (Finsupp.single i 1) y = y.sum fun j yj ↦ A i j * yj := by
  rw [finsuppBilin_apply, Finsupp.sum_single_index] <;> simp

/-- Expansion of `A.finsuppBilin x y` along the support of `y` in terms of pairings
`A.finsuppBilin x (Finsupp.single i 1)` with standard basis elements. -/
theorem finsuppBilin_eq_sum_single_right (A : Matrix ι ι R) (x y : ι →₀ R) :
    A.finsuppBilin x y = y.sum fun i yi ↦ yi * A.finsuppBilin x (Finsupp.single i 1) := by
  conv_lhs => rw [← Finsupp.sum_single y]
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun i _ ↦ ?_
  have hsmul : Finsupp.single i (y i) = (y i) • Finsupp.single i (1 : R) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsmul, map_smul, smul_eq_mul]

/-- Symmetry of `A.finsuppBilin` on vectors supported inside a subset `S` on which `A` is
symmetric. -/
theorem finsuppBilin_comm_of_symmOn {A : Matrix ι ι R} {S : Set ι}
    (hSymm : ∀ ⦃i⦄, i ∈ S → ∀ ⦃j⦄, j ∈ S → A i j = A j i)
    {x y : ι →₀ R} (hx : (x.support : Set ι) ⊆ S) (hy : (y.support : Set ι) ⊆ S) :
    A.finsuppBilin x y = A.finsuppBilin y x := by
  rw [finsuppBilin_apply, finsuppBilin_apply, Finsupp.sum_comm]
  refine Finsupp.sum_congr fun j hj ↦ Finsupp.sum_congr fun i hi ↦ ?_
  rw [hSymm (hx hi) (hy hj)]
  ring

/-- Global symmetry of `A.finsuppBilin` when `A` is a symmetric matrix. -/
theorem finsuppBilin_comm {A : Matrix ι ι R} (hA : A.IsSymm) (x y : ι →₀ R) :
    A.finsuppBilin x y = A.finsuppBilin y x := by
  rw [finsuppBilin_apply, finsuppBilin_apply, Finsupp.sum_comm]
  refine Finsupp.sum_congr fun j _ ↦ Finsupp.sum_congr fun i _ ↦ ?_
  rw [hA.apply i j]
  ring

/-- Scalar extension of `Matrix.finsuppBilin` along a ring homomorphism `f : R →+* S'`. -/
theorem map_finsuppBilin {S' : Type*} [CommRing S'] (f : R →+* S')
    (A : Matrix ι ι R) (x y : ι →₀ R) :
    (A.map f).finsuppBilin (x.mapRange f f.map_zero) (y.mapRange f f.map_zero) =
      f (A.finsuppBilin x y) := by
  have hx0 (i : ι) :
      (y.mapRange f f.map_zero).sum (fun j yj ↦ (0 : S') * (A.map f) i j * yj) = 0 := by simp
  rw [finsuppBilin_apply, finsuppBilin_apply, map_finsuppSum, Finsupp.sum_mapRange_index hx0]
  refine Finsupp.sum_congr fun i _ ↦ ?_
  have hy0 (j : ι) : f (x i) * (A.map f) i j * (0 : S') = 0 := by simp
  rw [map_finsuppSum, Finsupp.sum_mapRange_index hy0]
  exact Finsupp.sum_congr fun _ _ ↦ by simp

/-- On a finite index type `ι`, `A.finsuppBilin` agrees with `x ⬝ᵥ (A *ᵥ y)` via
`Finsupp.equivFunOnFinite.symm`. -/
theorem finsuppBilin_equivFunOnFinite_symm_eq_dotProduct_mulVec [Fintype ι]
    (A : Matrix ι ι R) (x y : ι → R) :
    A.finsuppBilin (Finsupp.equivFunOnFinite.symm x) (Finsupp.equivFunOnFinite.symm y) =
      x ⬝ᵥ (A *ᵥ y) := by
  rw [finsuppBilin_apply, Finsupp.sum_fintype _ _ (by intro; simp)]
  simp only [dotProduct, mulVec, Finsupp.equivFunOnFinite_symm_apply_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.sum_fintype _ _ (by intro; simp), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, mul_assoc]

end BilinForm

/-! ### Part 2: Off-Diagonal Nonnegativity, Negative Definiteness, and Connectivity -/

section OffDiagNonneg

/-- A matrix `A : Matrix ι ι R` is *off-diagonally nonnegative* if `0 ≤ A i j` whenever `i ≠ j`. -/
def IsOffDiagNonneg {ι R : Type*} [Zero R] [LE R] (A : Matrix ι ι R) : Prop :=
  ∀ ⦃i j : ι⦄, i ≠ j → 0 ≤ A i j

/-- Definitional unfolding of `Matrix.IsOffDiagNonneg`. -/
theorem isOffDiagNonneg_def {ι R : Type*} [Zero R] [LE R] (A : Matrix ι ι R) :
    A.IsOffDiagNonneg = (∀ ⦃i j : ι⦄, i ≠ j → 0 ≤ A i j) := rfl

/-- Off-diagonal entrywise characterization of `Matrix.IsOffDiagNonneg`. -/
@[grind =] theorem isOffDiagNonneg_iff {ι R : Type*} [Zero R] [LE R] {A : Matrix ι ι R} :
    A.IsOffDiagNonneg ↔ ∀ ⦃i j : ι⦄, i ≠ j → 0 ≤ A i j := Iff.rfl

/-- Applying `Matrix.IsOffDiagNonneg` at distinct indices `i ≠ j`. -/
theorem IsOffDiagNonneg.apply {ι R : Type*} [Zero R] [LE R] {A : Matrix ι ι R}
    (h : A.IsOffDiagNonneg) {i j : ι} (hij : i ≠ j) : 0 ≤ A i j := h hij

/-- Restriction of an off-diagonally nonnegative matrix along an injective reindexing `e`. -/
theorem IsOffDiagNonneg.submatrix {ι κ R : Type*} [Zero R] [LE R] {A : Matrix ι ι R}
    (h : A.IsOffDiagNonneg) {e : κ → ι} (he : Function.Injective e) :
    (A.submatrix e e).IsOffDiagNonneg := fun _ _ hij ↦ h (he.ne hij)

/-- Scalar extension of `Matrix.IsOffDiagNonneg` along a monotone ring homomorphism. -/
theorem IsOffDiagNonneg.map {ι R S' : Type*} [Semiring R] [Preorder R] [Semiring S'] [Preorder S']
    {A : Matrix ι ι R} (h : A.IsOffDiagNonneg) {f : R →+* S'} (hf : Monotone f) :
    (A.map f).IsOffDiagNonneg := fun _ _ hij ↦ f.map_zero ▸ hf (h hij)

end OffDiagNonneg

section IsNegDefOn

variable {ι R : Type*} [CommRing R] [PartialOrder R]

/-- A matrix `A : Matrix ι ι R` is *negative definite on `S : Set ι`* if `A` is symmetric on `S`
and `A.finsuppBilin x x < 0` for every nonzero `x : ι →₀ R` with `(x.support : Set ι) ⊆ S`. -/
def IsNegDefOn (A : Matrix ι ι R) (S : Set ι) : Prop :=
  (∀ ⦃i⦄, i ∈ S → ∀ ⦃j⦄, j ∈ S → A i j = A j i) ∧
    ∀ ⦃x : ι →₀ R⦄, (x.support : Set ι) ⊆ S → x ≠ 0 → A.finsuppBilin x x < 0

/-- Definitional unfolding of `Matrix.IsNegDefOn`. -/
theorem isNegDefOn_def (A : Matrix ι ι R) (S : Set ι) :
    A.IsNegDefOn S =
      ((∀ ⦃i⦄, i ∈ S → ∀ ⦃j⦄, j ∈ S → A i j = A j i) ∧
        ∀ ⦃x : ι →₀ R⦄, (x.support : Set ι) ⊆ S → x ≠ 0 → A.finsuppBilin x x < 0) := rfl

/-- Conjunctive characterization of `Matrix.IsNegDefOn`. -/
@[grind =] theorem isNegDefOn_iff {A : Matrix ι ι R} {S : Set ι} :
    A.IsNegDefOn S ↔
      (∀ ⦃i⦄, i ∈ S → ∀ ⦃j⦄, j ∈ S → A i j = A j i) ∧
        ∀ ⦃x : ι →₀ R⦄, (x.support : Set ι) ⊆ S → x ≠ 0 → A.finsuppBilin x x < 0 := Iff.rfl

/-- Symmetry of `A` on `S` extracted from `A.IsNegDefOn S`. -/
theorem IsNegDefOn.symmOn {A : Matrix ι ι R} {S : Set ι} (h : A.IsNegDefOn S)
    {i : ι} (hi : i ∈ S) {j : ι} (hj : j ∈ S) : A i j = A j i := h.1 hi hj

/-- Strict negativity of self-pairings on nonzero vectors supported in `S`. -/
theorem IsNegDefOn.finsuppBilin_self_neg {A : Matrix ι ι R} {S : Set ι} (h : A.IsNegDefOn S)
    {x : ι →₀ R} (hxS : (x.support : Set ι) ⊆ S) (hx : x ≠ 0) :
    A.finsuppBilin x x < 0 := h.2 hxS hx

/-- Nonpositivity of self-pairings on all vectors supported in `S`. -/
theorem IsNegDefOn.finsuppBilin_self_nonpos {A : Matrix ι ι R} {S : Set ι} (h : A.IsNegDefOn S)
    {x : ι →₀ R} (hxS : (x.support : Set ι) ⊆ S) :
    A.finsuppBilin x x ≤ 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (h.finsuppBilin_self_neg hxS hx).le

/-- On a subset `S` where `A` is negative definite, the self-pairing of a vector supported in `S`
vanishes if and only if the vector is zero. -/
theorem IsNegDefOn.finsuppBilin_self_eq_zero_iff {A : Matrix ι ι R} {S : Set ι}
    (h : A.IsNegDefOn S) {x : ι →₀ R} (hxS : (x.support : Set ι) ⊆ S) :
    A.finsuppBilin x x = 0 ↔ x = 0 :=
  ⟨fun h0 ↦ by_contra fun hx ↦ (h.finsuppBilin_self_neg hxS hx).ne h0, fun h0 ↦ by simp [h0]⟩

/-- Anti-monotonicity of `Matrix.IsNegDefOn` with respect to subset inclusion `S₁ ⊆ S₂`. -/
theorem IsNegDefOn.mono {A : Matrix ι ι R} {S₁ S₂ : Set ι} (hsub : S₁ ⊆ S₂)
    (h : A.IsNegDefOn S₂) : A.IsNegDefOn S₁ :=
  ⟨fun _ hi _ hj ↦ h.1 (hsub hi) (hsub hj), fun _ hx ↦ h.2 (Set.Subset.trans hx hsub)⟩

/-- Every matrix is vacuously negative definite on the empty set `∅`. -/
@[simp]
theorem isNegDefOn_empty (A : Matrix ι ι R) : A.IsNegDefOn ∅ :=
  ⟨fun _ hi ↦ False.elim hi, fun _ hx hne ↦
    False.elim (hne (Finsupp.support_eq_empty.mp (Finset.coe_eq_empty.mp
      (Set.subset_empty_iff.mp hx))))⟩

/-- Over a nontrivial ring, every diagonal entry `A i i` with `i ∈ S` is strictly negative when
`A.IsNegDefOn S`. -/
theorem IsNegDefOn.diag_neg [Nontrivial R] {A : Matrix ι ι R} {S : Set ι} (h : A.IsNegDefOn S)
    {i : ι} (hi : i ∈ S) : A i i < 0 := by
  have h1 : Finsupp.single i (1 : R) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have hsupp : ((Finsupp.single i (1 : R)).support : Set ι) ⊆ S :=
    Set.Subset.trans (mod_cast Finsupp.support_single_subset) (Set.singleton_subset_iff.mpr hi)
  simpa using h.2 hsupp h1

/-- If `A.IsNegDefOn S`, then the principal submatrix `A.submatrix Subtype.val Subtype.val` on `S`
is globally negative definite (`IsNegDefOn Set.univ`). -/
theorem IsNegDefOn.submatrix_subtype {A : Matrix ι ι R} {S : Set ι} (h : A.IsNegDefOn S) :
    (A.submatrix (Subtype.val : S → ι) Subtype.val).IsNegDefOn Set.univ := by
  refine ⟨fun i _ j _ ↦ h.1 i.property j.property, fun x _ hx ↦ ?_⟩
  let y : ι →₀ R := x.embDomain ⟨Subtype.val, Subtype.val_injective⟩
  have hy_supp : (y.support : Set ι) ⊆ S := by
    intro k hk
    rw [Finset.mem_coe, Finsupp.support_embDomain, Finset.mem_map] at hk
    obtain ⟨s, _, rfl⟩ := hk
    exact s.property
  have hval : (A.submatrix (Subtype.val : S → ι) Subtype.val).finsuppBilin x x =
      A.finsuppBilin y y := by
    rw [finsuppBilin_apply, finsuppBilin_apply, Finsupp.sum_embDomain]
    exact Finsupp.sum_congr fun _ _ ↦ by rw [Finsupp.sum_embDomain]; rfl
  rw [hval]
  exact h.2 hy_supp (mt Finsupp.embDomain_eq_zero.mp hx)

/-- Over an ordered commutative ring with trivial star involution, global negative definiteness
`A.IsNegDefOn Set.univ` is equivalent to Mathlib positive definiteness `(-A).PosDef`. -/
theorem isNegDefOn_univ_iff_neg_posDef [IsOrderedAddMonoid R] [StarRing R] [TrivialStar R]
    {A : Matrix ι ι R} :
    A.IsNegDefOn Set.univ ↔ (-A).PosDef := by
  have hsum (x : ι →₀ R) :
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (-A) i j * xj) = -A.finsuppBilin x x := by
    rw [finsuppBilin_apply, ← Finsupp.sum_neg]
    refine Finsupp.sum_congr fun i _ ↦ ?_
    rw [← Finsupp.sum_neg]
    exact Finsupp.sum_congr fun _ _ ↦ by simp
  refine ⟨fun h ↦ ⟨?_, fun x hx ↦ ?_⟩, fun h ↦ ⟨fun i _ j _ ↦ ?_, fun x _ hx ↦ ?_⟩⟩
  · exact isHermitian_iff_isSymm.mpr
      (IsSymm.neg (IsSymm.ext fun i j ↦ h.1 (Set.mem_univ j) (Set.mem_univ i)))
  · rw [hsum, neg_pos]; exact h.2 (Set.subset_univ _) hx
  · exact neg_inj.mp ((isHermitian_iff_isSymm.mp h.1).apply j i)
  · have hgt := h.2 hx; rwa [hsum, neg_pos] at hgt

end IsNegDefOn

section IntersectionConnectedIn

/-- Two indices `i, j ∈ S` are *intersection-connected in `S`* with respect to `A` if they belong
to `S` and are related by the reflexive-transitive closure of the adjacency relation inside `S`
linking distinct `u ≠ v` in `S` whenever `0 < A u v`. -/
def IntersectionConnectedIn {ι R : Type*} [Zero R] [LT R] (A : Matrix ι ι R) (S : Set ι)
    (i j : ι) : Prop :=
  i ∈ S ∧ j ∈ S ∧ Relation.ReflTransGen (fun u v ↦ u ∈ S ∧ v ∈ S ∧ u ≠ v ∧ 0 < A u v) i j

/-- Definitional unfolding of `Matrix.IntersectionConnectedIn`. -/
theorem intersectionConnectedIn_def {ι R : Type*} [Zero R] [LT R] (A : Matrix ι ι R) (S : Set ι)
    (i j : ι) :
    A.IntersectionConnectedIn S i j =
      (i ∈ S ∧ j ∈ S ∧
        Relation.ReflTransGen (fun u v ↦ u ∈ S ∧ v ∈ S ∧ u ≠ v ∧ 0 < A u v) i j) := rfl

/-- Conjunctive characterization of `Matrix.IntersectionConnectedIn`. -/
@[grind =] theorem intersectionConnectedIn_iff {ι R : Type*} [Zero R] [LT R]
    {A : Matrix ι ι R} {S : Set ι}
    {i j : ι} :
    A.IntersectionConnectedIn S i j ↔
      i ∈ S ∧ j ∈ S ∧
        Relation.ReflTransGen (fun u v ↦ u ∈ S ∧ v ∈ S ∧ u ≠ v ∧ 0 < A u v) i j := Iff.rfl

/-- Reflexivity of `Matrix.IntersectionConnectedIn` for `i ∈ S`. -/
theorem IntersectionConnectedIn.refl {ι R : Type*} [Zero R] [LT R] (A : Matrix ι ι R) {S : Set ι}
    {i : ι} (hi : i ∈ S) : A.IntersectionConnectedIn S i i :=
  ⟨hi, hi, Relation.ReflTransGen.refl⟩

/-- Transitivity of `Matrix.IntersectionConnectedIn`. -/
theorem IntersectionConnectedIn.trans {ι R : Type*} [Zero R] [LT R] {A : Matrix ι ι R} {S : Set ι}
    {i j k : ι} (hij : A.IntersectionConnectedIn S i j)
    (hjk : A.IntersectionConnectedIn S j k) :
    A.IntersectionConnectedIn S i k :=
  ⟨hij.1, hjk.2.1, hij.2.2.trans hjk.2.2⟩

/-- Symmetry of `Matrix.IntersectionConnectedIn` on a subset `S` where `A.IsNegDefOn S`. -/
theorem IntersectionConnectedIn.symm {ι R : Type*} [CommRing R] [PartialOrder R]
    {A : Matrix ι ι R} {S : Set ι} (hNeg : A.IsNegDefOn S) {i j : ι}
    (hij : A.IntersectionConnectedIn S i j) :
    A.IntersectionConnectedIn S j i := by
  rcases hij with ⟨hi, hj, hrel⟩
  refine ⟨hj, hi, ?_⟩
  clear hi hj
  induction hrel with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u v _ huv ih =>
    rcases huv with ⟨huS, hvS, huv_ne, hAuv⟩
    exact Relation.ReflTransGen.head ⟨hvS, huS, huv_ne.symm, hNeg.symmOn huS hvS ▸ hAuv⟩ ih

end IntersectionConnectedIn

/-! ### Part 3: Orthogonal Sign Decomposition and Cross-Pairing Nonnegativity -/

section SignDecomposition

/-- Pointwise evaluation of the positive part `x⁺` on `ι →₀ R`. -/
@[simp, grind =]
theorem posPart_apply_finsupp {ι R : Type*} [CommRing R] [LinearOrder R] (x : ι →₀ R) (i : ι) :
    x⁺ i = (x i)⁺ := by simp [posPart_def]

/-- Pointwise evaluation of the negative part `x⁻` on `ι →₀ R`. -/
@[simp, grind =]
theorem negPart_apply_finsupp {ι R : Type*} [CommRing R] [LinearOrder R] (x : ι →₀ R) (i : ι) :
    x⁻ i = (x i)⁻ := by simp [negPart_def]

/-- Orthogonal lattice decomposition `x = x⁺ - x⁻` with `0 ≤ x⁺` and `0 ≤ x⁻` in `ι →₀ R`. -/
theorem posPart_sub_negPart_finsupp {ι R : Type*} [CommRing R] [LinearOrder R]
    [IsOrderedAddMonoid R] (x : ι →₀ R) :
    0 ≤ x⁺ ∧ 0 ≤ x⁻ ∧ x⁺ - x⁻ = x :=
  ⟨posPart_nonneg x, negPart_nonneg x, posPart_sub_negPart x⟩

/-- An index `i` belongs to `x⁺.support` if and only if `0 < x i`. -/
@[simp high, grind =]
theorem mem_support_posPart_iff {ι R : Type*} [CommRing R] [LinearOrder R] (x : ι →₀ R) (i : ι) :
    i ∈ x⁺.support ↔ 0 < x i := by
  rw [Finsupp.mem_support_iff, posPart_apply_finsupp, ne_eq, posPart_eq_zero, not_le]

/-- An index `i` belongs to `x⁻.support` if and only if `x i < 0`. -/
@[simp high, grind =]
theorem mem_support_negPart_iff {ι R : Type*} [CommRing R] [LinearOrder R] [IsOrderedAddMonoid R]
    (x : ι →₀ R) (i : ι) :
    i ∈ x⁻.support ↔ x i < 0 := by
  rw [Finsupp.mem_support_iff, negPart_apply_finsupp, ne_eq, negPart_eq_zero, not_le]

/-- The positive and negative parts `x⁺` and `x⁻` of `x : ι →₀ R` have disjoint finite supports. -/
theorem disjoint_support_posPart_negPart {ι R : Type*} [CommRing R] [LinearOrder R]
    [IsOrderedAddMonoid R] (x : ι →₀ R) :
    Disjoint x⁺.support x⁻.support :=
  Finset.disjoint_left.mpr fun i hip hin ↦
    ((mem_support_posPart_iff x i).mp hip).not_gt ((mem_support_negPart_iff x i).mp hin)

/-- If `A` is off-diagonally nonnegative, any two nonnegative finitely supported vectors `u, v ≥ 0`
with disjoint supports pair nonnegatively: `0 ≤ A.finsuppBilin u v`. -/
theorem finsuppBilin_nonneg_of_disjoint_support {ι R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {A : Matrix ι ι R} (hOff : A.IsOffDiagNonneg)
    {u v : ι →₀ R} (hu : 0 ≤ u) (hv : 0 ≤ v) (hdisj : Disjoint u.support v.support) :
    0 ≤ A.finsuppBilin u v := by
  rw [finsuppBilin_apply]
  refine Finsupp.sum_nonneg fun i hi ↦ Finsupp.sum_nonneg fun j hj ↦ ?_
  exact mul_nonneg (mul_nonneg (hu i) (hOff fun h ↦ Finset.disjoint_left.mp hdisj hi (h ▸ hj)))
    (hv j)

/-- Cross-pairing nonnegativity `0 ≤ A.finsuppBilin x⁺ x⁻` when `A.IsOffDiagNonneg`. -/
theorem IsOffDiagNonneg.finsuppBilin_posPart_negPart_nonneg {ι R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] {A : Matrix ι ι R}
    (hOff : A.IsOffDiagNonneg) (x : ι →₀ R) :
    0 ≤ A.finsuppBilin x⁺ x⁻ :=
  finsuppBilin_nonneg_of_disjoint_support hOff (posPart_nonneg x) (negPart_nonneg x)
    (disjoint_support_posPart_negPart x)

/-- Cross-pairing nonnegativity `0 ≤ A.finsuppBilin x⁻ x⁺` when `A.IsOffDiagNonneg`. -/
theorem IsOffDiagNonneg.finsuppBilin_negPart_posPart_nonneg {ι R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] {A : Matrix ι ι R}
    (hOff : A.IsOffDiagNonneg) (x : ι →₀ R) :
    0 ≤ A.finsuppBilin x⁻ x⁺ :=
  finsuppBilin_nonneg_of_disjoint_support hOff (negPart_nonneg x) (posPart_nonneg x)
    (disjoint_support_posPart_negPart x).symm

end SignDecomposition

/-! ### Part 4: Kollár–Mori's Negativity Lemma and Connectedness Dichotomy -/

section NegativityLemma

variable {ι R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Kollár–Mori Negativity Lemma (effectivity from relative antinefness)**: over any strictly
ordered commutative ring `R`, if `A` is off-diagonally nonnegative and negative definite on `S`,
`0 ≤ D j` for every `j ∉ S`, and `A.finsuppBilin D (Finsupp.single i 1) ≤ 0` for every `i ∈ S`
with `D i < 0`, then `0 ≤ D` on all of `ι`. -/
theorem IsNegDefOn.nonneg_of_finsuppBilin_single_nonpos {A : Matrix ι ι R} {S : Set ι}
    (hNeg : A.IsNegDefOn S) (hOff : A.IsOffDiagNonneg) {D : ι →₀ R}
    (hOut : ∀ j ∉ S, 0 ≤ D j)
    (hIn : ∀ i ∈ S, D i < 0 → A.finsuppBilin D (Finsupp.single i 1) ≤ 0) :
    0 ≤ D := by
  have hsupp : (D⁻.support : Set ι) ⊆ S := fun j hj ↦
    by_contra fun hjS ↦ ((mem_support_negPart_iff D j).mp hj).not_ge (hOut j hjS)
  by_contra hD
  have hneg_ne : D⁻ ≠ 0 := fun h0 ↦ hD (by rw [← posPart_sub_negPart D, h0, sub_zero]; simp)
  have hself : A.finsuppBilin D⁻ D⁻ < 0 := hNeg.finsuppBilin_self_neg hsupp hneg_ne
  have hcross : 0 ≤ A.finsuppBilin D⁺ D⁻ := hOff.finsuppBilin_posPart_negPart_nonneg D
  have hpos : 0 < A.finsuppBilin D D⁻ := by
    have hsplit : A.finsuppBilin D D⁻ = A.finsuppBilin D⁺ D⁻ - A.finsuppBilin D⁻ D⁻ := by
      have hdecomp := (posPart_sub_negPart D).symm
      calc
        A.finsuppBilin D D⁻ = A.finsuppBilin (D⁺ - D⁻) D⁻ := by rw [← hdecomp]
        _ = A.finsuppBilin D⁺ D⁻ - A.finsuppBilin D⁻ D⁻ := by
          simp only [map_sub, LinearMap.sub_apply]
    linarith
  have hnonpos : A.finsuppBilin D D⁻ ≤ 0 := by
    rw [finsuppBilin_eq_sum_single_right]
    exact Finsupp.sum_nonpos fun i hi ↦
      mul_nonpos_of_nonneg_of_nonpos ((negPart_nonneg D) i)
        (hIn i (hsupp hi) ((mem_support_negPart_iff D i).mp hi))
  exact hpos.not_ge hnonpos

/-- Unconditional-on-`S` form of the Negativity Lemma: if `0 ≤ D j` outside `S` and
`A.finsuppBilin D (Finsupp.single i 1) ≤ 0` for all `i ∈ S`, then `0 ≤ D`. -/
theorem IsNegDefOn.nonneg_of_forall_mem_nonpos {A : Matrix ι ι R} {S : Set ι}
    (hNeg : A.IsNegDefOn S) (hOff : A.IsOffDiagNonneg) {D : ι →₀ R}
    (hOut : ∀ j ∉ S, 0 ≤ D j)
    (hIn : ∀ i ∈ S, A.finsuppBilin D (Finsupp.single i 1) ≤ 0) :
    0 ≤ D :=
  hNeg.nonneg_of_finsuppBilin_single_nonpos hOff hOut fun i hi _ ↦ hIn i hi

/-- **Dual Negativity Lemma (antieffectivity from relative nefness)**: if `D j ≤ 0` for every
`j ∉ S` and `0 ≤ A.finsuppBilin D (Finsupp.single i 1)` for every `i ∈ S` with `0 < D i`, then
`D ≤ 0` on all of `ι`. -/
theorem IsNegDefOn.nonpos_of_finsuppBilin_single_nonneg {A : Matrix ι ι R} {S : Set ι}
    (hNeg : A.IsNegDefOn S) (hOff : A.IsOffDiagNonneg) {D : ι →₀ R}
    (hOut : ∀ j ∉ S, D j ≤ 0)
    (hIn : ∀ i ∈ S, 0 < D i → 0 ≤ A.finsuppBilin D (Finsupp.single i 1)) :
    D ≤ 0 := by
  have hnegD : 0 ≤ -D := by
    refine hNeg.nonneg_of_finsuppBilin_single_nonpos hOff (fun j hj ↦ ?_) (fun i hi hlt ↦ ?_)
    · exact neg_nonneg.mpr (hOut j hj)
    · change -(D i) < 0 at hlt
      rw [map_neg, LinearMap.neg_apply]
      exact neg_nonpos.mpr (hIn i hi (neg_neg_iff_pos.mp hlt))
  exact fun k ↦ neg_nonneg.mp (hnegD k)

/-- Unconditional-on-`S` form of the dual Negativity Lemma: if `D j ≤ 0` outside `S` and
`0 ≤ A.finsuppBilin D (Finsupp.single i 1)` for all `i ∈ S`, then `D ≤ 0`. -/
theorem IsNegDefOn.nonpos_of_forall_mem_nonneg {A : Matrix ι ι R} {S : Set ι}
    (hNeg : A.IsNegDefOn S) (hOff : A.IsOffDiagNonneg) {D : ι →₀ R}
    (hOut : ∀ j ∉ S, D j ≤ 0)
    (hIn : ∀ i ∈ S, 0 ≤ A.finsuppBilin D (Finsupp.single i 1)) :
    D ≤ 0 :=
  hNeg.nonpos_of_finsuppBilin_single_nonneg hOff hOut fun i hi _ ↦ hIn i hi

/-- **Vanishing propagation along positive intersections**: if `0 ≤ D`,
`A.finsuppBilin D (Finsupp.single k 1) ≤ 0` for all `k ∈ S`, and `i, j ∈ S` are
intersection-connected in `S`, then `D i = 0` implies `D j = 0`. -/
theorem IsNegDefOn.apply_eq_zero_of_intersectionConnectedIn {A : Matrix ι ι R} {S : Set ι}
    (hNeg : A.IsNegDefOn S) (hOff : A.IsOffDiagNonneg) {D : ι →₀ R}
    (hD : 0 ≤ D) (hIn : ∀ i ∈ S, A.finsuppBilin D (Finsupp.single i 1) ≤ 0)
    {i j : ι} (hConn : A.IntersectionConnectedIn S i j) (hDi : D i = 0) :
    D j = 0 := by
  rcases hConn with ⟨_, _, hrel⟩
  clear *- hNeg hOff hD hIn hDi hrel
  induction hrel with
  | refl => exact hDi
  | @tail u v _ huv ih =>
    rcases huv with ⟨huS, hvS, _, hAuv⟩
    have hAvu : 0 < A v u := hNeg.symmOn huS hvS ▸ hAuv
    by_contra hDv_ne
    have hDv_pos : 0 < D v := lt_of_le_of_ne (hD v) (Ne.symm hDv_ne)
    have hpair_pos : 0 < A.finsuppBilin D (Finsupp.single u 1) := by
      rw [finsuppBilin_single_right, Finsupp.sum]
      refine Finset.sum_pos' (fun k _ ↦ ?_)
        ⟨v, Finsupp.mem_support_iff.mpr hDv_ne, mul_pos hDv_pos hAvu⟩
      rcases eq_or_ne k u with rfl | hku
      · rw [ih, zero_mul]
      · exact mul_nonneg (hD k) (hOff hku)
    exact hpair_pos.not_ge (hIn u huS)

/-- **Strict support dichotomy on pairwise intersection-connected subsets**: if `S` is pairwise
intersection-connected with respect to `A`, `0 ≤ D`, and `A.finsuppBilin D (Finsupp.single i 1) ≤ 0`
for every `i ∈ S`, then either `D i = 0` for all `i ∈ S` or `0 < D i` for all `i ∈ S`. -/
theorem IsNegDefOn.forall_eq_zero_or_forall_pos_on {A : Matrix ι ι R} {S : Set ι}
    (hNeg : A.IsNegDefOn S) (hOff : A.IsOffDiagNonneg)
    (hConn : ∀ ⦃i⦄, i ∈ S → ∀ ⦃j⦄, j ∈ S → A.IntersectionConnectedIn S i j)
    {D : ι →₀ R} (hD : 0 ≤ D) (hIn : ∀ i ∈ S, A.finsuppBilin D (Finsupp.single i 1) ≤ 0) :
    (∀ i ∈ S, D i = 0) ∨ (∀ i ∈ S, 0 < D i) := by
  by_cases hzero : ∃ i ∈ S, D i = 0
  · rcases hzero with ⟨i, hiS, hDi⟩
    exact Or.inl fun j hjS ↦
      hNeg.apply_eq_zero_of_intersectionConnectedIn hOff hD hIn (hConn hiS hjS) hDi
  · push Not at hzero
    exact Or.inr fun i hiS ↦ lt_of_le_of_ne (hD i) (Ne.symm (hzero i hiS))

end NegativityLemma

/-! ### Part 5: Invertibility, Inverse Nonpositivity, and Finite Principal Solver -/

section OrderedField

private lemma finsuppBilin_equivFunOnFinite_symm_single {ι R : Type*} [CommRing R] [PartialOrder R]
    [Fintype ι] {A : Matrix ι ι R} (hNeg : A.IsNegDefOn Set.univ) (v : ι → R) (i : ι) :
    A.finsuppBilin (Finsupp.equivFunOnFinite.symm v) (Finsupp.single i 1) = (A *ᵥ v) i := by
  rw [finsuppBilin_single_right, Finsupp.sum_fintype _ _ (by intro; simp)]
  simp only [mulVec, dotProduct, Finsupp.equivFunOnFinite_symm_apply_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hNeg.symmOn (Set.mem_univ i) (Set.mem_univ j),
    mul_comm]

/-- On a finite index type over a partially ordered field, global negative definiteness of `A`
forces `A.mulVec` to be injective. -/
theorem IsNegDefOn.mulVec_injective {ι 𝕜 : Type*} [Fintype ι] [Field 𝕜] [PartialOrder 𝕜]
    {A : Matrix ι ι 𝕜} (hNeg : A.IsNegDefOn Set.univ) :
    Function.Injective A.mulVec := by
  intro u v huv
  by_contra hne
  have hsub : A *ᵥ (u - v) = 0 := by rw [mulVec_sub, huv, sub_self]
  have hx : Finsupp.equivFunOnFinite.symm (u - v) ≠ 0 := fun h0 ↦
    sub_ne_zero.mpr hne (funext fun k ↦ congrArg (fun f : ι →₀ 𝕜 ↦ f k) h0)
  have hlt := hNeg.finsuppBilin_self_neg (Set.subset_univ _) hx
  rw [finsuppBilin_equivFunOnFinite_symm_eq_dotProduct_mulVec, hsub, dotProduct_zero] at hlt
  exact hlt.false

/-- On a finite index type over a partially ordered field, a globally negative-definite matrix `A`
is a unit in `Matrix ι ι 𝕜`. -/
theorem IsNegDefOn.isUnit {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Field 𝕜] [PartialOrder 𝕜]
    {A : Matrix ι ι 𝕜} (hNeg : A.IsNegDefOn Set.univ) : IsUnit A :=
  mulVec_injective_iff_isUnit.mp hNeg.mulVec_injective

/-- On a finite index type over a partially ordered field, a globally negative-definite matrix `A`
has nonzero determinant `A.det ≠ 0`. -/
theorem IsNegDefOn.det_ne_zero {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Field 𝕜]
    [PartialOrder 𝕜] {A : Matrix ι ι 𝕜} (hNeg : A.IsNegDefOn Set.univ) : A.det ≠ 0 :=
  isUnit_iff_ne_zero.mp (A.isUnit_iff_isUnit_det.mp hNeg.isUnit)

variable {ι 𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- Over a linearly ordered field `𝕜` on a finite index set `ι`, if `A` is off-diagonally
nonnegative and globally negative definite, then for every `b ≤ 0` the unique solution
`v = A⁻¹ *ᵥ b` to `A *ᵥ v = b` satisfies `0 ≤ A⁻¹ *ᵥ b`. -/
theorem IsNegDefOn.mulVec_inv_nonneg_of_nonpos [Fintype ι] [DecidableEq ι] {A : Matrix ι ι 𝕜}
    (hNeg : A.IsNegDefOn Set.univ) (hOff : A.IsOffDiagNonneg) {b : ι → 𝕜} (hb : b ≤ 0) :
    0 ≤ A⁻¹ *ᵥ b := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hNeg.isUnit
  have hAv : A *ᵥ (A⁻¹ *ᵥ b) = b := by rw [mulVec_mulVec, A.mul_nonsing_inv hdet, one_mulVec]
  have hD : 0 ≤ Finsupp.equivFunOnFinite.symm (A⁻¹ *ᵥ b) := by
    refine hNeg.nonneg_of_forall_mem_nonpos hOff (fun j hj ↦ (hj (Set.mem_univ j)).elim) ?_
    intro i _
    rw [finsuppBilin_equivFunOnFinite_symm_single hNeg, hAv]
    exact hb i
  exact fun i ↦ hD i

/-- Every entry of the inverse `A⁻¹` of an off-diagonally nonnegative, globally negative-definite
matrix `A` over a linearly ordered field is nonpositive: `(A⁻¹) i j ≤ 0`. -/
theorem IsNegDefOn.inv_apply_nonpos [Fintype ι] [DecidableEq ι] {A : Matrix ι ι 𝕜}
    (hNeg : A.IsNegDefOn Set.univ) (hOff : A.IsOffDiagNonneg) (i j : ι) :
    (A⁻¹) i j ≤ 0 := by
  let ej : ι → 𝕜 := Pi.single j 1
  have hb : -ej ≤ 0 := fun k ↦ by
    simp only [ej, Pi.neg_apply, Pi.zero_apply]
    rcases eq_or_ne k j with rfl | hkj <;> simp [Pi.single_eq_of_ne, *]
  have hi : (0 : 𝕜) ≤ (A⁻¹ *ᵥ (-ej)) i := hNeg.mulVec_inv_nonneg_of_nonpos hOff hb i
  have hcol : (A⁻¹ *ᵥ (-ej)) i = -(A⁻¹) i j := by simp [ej, mulVec_neg, mulVec_single]
  linarith

/-- Every diagonal entry `(A⁻¹) i i` of the inverse of an off-diagonally nonnegative, globally
negative-definite matrix `A` over a linearly ordered field is strictly negative. -/
theorem IsNegDefOn.inv_diag_neg [Fintype ι] [DecidableEq ι] {A : Matrix ι ι 𝕜}
    (hNeg : A.IsNegDefOn Set.univ) (hOff : A.IsOffDiagNonneg) (i : ι) :
    (A⁻¹) i i < 0 := by
  refine lt_of_le_of_ne (hNeg.inv_apply_nonpos hOff i i) fun hzero ↦ ?_
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hNeg.isUnit
  have hmul : (A * A⁻¹) i i = 1 := by rw [A.mul_nonsing_inv hdet, one_apply_eq]
  have hnonpos : (A * A⁻¹) i i ≤ 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_nonpos fun k _ ↦ ?_
    rcases eq_or_ne i k with rfl | hik
    · rw [hzero, mul_zero]
    · exact mul_nonpos_of_nonneg_of_nonpos (hOff hik) (hNeg.inv_apply_nonpos hOff k i)
  linarith

/-- Whenever `i, j ∈ ι` are intersection-connected in `Set.univ`, the inverse entry `(A⁻¹) i j` of
an off-diagonally nonnegative, globally negative-definite matrix `A` is strictly negative. -/
theorem IsNegDefOn.inv_apply_neg_of_intersectionConnectedIn [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι 𝕜} (hNeg : A.IsNegDefOn Set.univ) (hOff : A.IsOffDiagNonneg)
    {i j : ι} (hConn : A.IntersectionConnectedIn Set.univ i j) :
    (A⁻¹) i j < 0 := by
  refine lt_of_le_of_ne (hNeg.inv_apply_nonpos hOff i j) fun hzero ↦ ?_
  let ej : ι → 𝕜 := Pi.single j 1
  let w : ι → 𝕜 := A⁻¹ *ᵥ (-ej)
  have hw_eq (k : ι) : w k = -(A⁻¹) k j := by simp [w, ej, mulVec_neg, mulVec_single]
  let D : ι →₀ 𝕜 := Finsupp.equivFunOnFinite.symm w
  have hD_nonneg : 0 ≤ D := fun k ↦ by
    change 0 ≤ w k; linarith [hw_eq k, hNeg.inv_apply_nonpos hOff k j]
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hNeg.isUnit
  have hAw : A *ᵥ w = -ej := by simp only [w, mulVec_mulVec, A.mul_nonsing_inv hdet, one_mulVec]
  have hIn (k : ι) (_ : k ∈ (Set.univ : Set ι)) : A.finsuppBilin D (Finsupp.single k 1) ≤ 0 := by
    rw [finsuppBilin_equivFunOnFinite_symm_single hNeg, hAw]
    simp only [ej, Pi.neg_apply]
    rcases eq_or_ne k j with rfl | hkj <;> simp [Pi.single_eq_of_ne, *]
  have hDi : D i = 0 := by change w i = 0; rw [hw_eq, hzero, neg_zero]
  have hDj : D j = 0 :=
    hNeg.apply_eq_zero_of_intersectionConnectedIn hOff hD_nonneg hIn hConn hDi
  change w j = 0 at hDj
  rw [hw_eq, neg_eq_zero] at hDj
  exact (hNeg.inv_diag_neg hOff j).ne hDj

/-- **Finite principal subsystem solver on arbitrary index sets**: for any index type `ι`, subset
`S : Set ι` with `A.IsNegDefOn S`, finite subset `T : Finset ι` with `(T : Set ι) ⊆ S`, and target
function `b : ι → 𝕜` over a linearly ordered field `𝕜`, there exists a unique finitely supported
divisor `δ : ι →₀ 𝕜` with `(δ.support : Set ι) ⊆ (T : Set ι)` such that
`A.finsuppBilin δ (Finsupp.single t 1) = b t` for all `t ∈ T`; moreover, if `A.IsOffDiagNonneg` and
`b t ≤ 0` for all `t ∈ T`, then `0 ≤ δ`. -/
theorem IsNegDefOn.existsUnique_supported_finsuppBilin_eq {A : Matrix ι ι 𝕜} {S : Set ι}
    (hNeg : A.IsNegDefOn S) {T : Finset ι} (hTS : (T : Set ι) ⊆ S) (b : ι → 𝕜) :
    (∃! δ : ι →₀ 𝕜, (δ.support : Set ι) ⊆ (T : Set ι) ∧
      ∀ t ∈ T, A.finsuppBilin δ (Finsupp.single t 1) = b t) ∧
    (A.IsOffDiagNonneg → (∀ t ∈ T, b t ≤ 0) →
      ∀ δ : ι →₀ 𝕜, (δ.support : Set ι) ⊆ (T : Set ι) →
        (∀ t ∈ T, A.finsuppBilin δ (Finsupp.single t 1) = b t) → 0 ≤ δ) := by
  classical
  have hNegT_set : A.IsNegDefOn (T : Set ι) := hNeg.mono hTS
  let AT : Matrix ↥T ↥T 𝕜 := A.submatrix Subtype.val Subtype.val
  have hNegT : AT.IsNegDefOn Set.univ := hNegT_set.submatrix_subtype
  have hdet : IsUnit AT.det := AT.isUnit_iff_isUnit_det.mp hNegT.isUnit
  let bT : ↥T → 𝕜 := fun t ↦ b t.val
  let vT : ↥T → 𝕜 := AT⁻¹ *ᵥ bT
  have hATv : AT *ᵥ vT = bT := by simp only [vT, mulVec_mulVec, AT.mul_nonsing_inv hdet, one_mulVec]
  let δ₀ : ι →₀ 𝕜 :=
    (Finsupp.equivFunOnFinite.symm vT).embDomain ⟨Subtype.val, Subtype.val_injective⟩
  have hδ₀_supp : (δ₀.support : Set ι) ⊆ (T : Set ι) := by
    intro k hk
    rw [Finset.mem_coe, Finsupp.support_embDomain, Finset.mem_map] at hk
    obtain ⟨t, _, rfl⟩ := hk
    exact t.property
  have hδ₀_eq : ∀ t ∈ T, A.finsuppBilin δ₀ (Finsupp.single t 1) = b t := by
    intro t ht
    have hsum : A.finsuppBilin δ₀ (Finsupp.single t 1) =
        AT.finsuppBilin (Finsupp.equivFunOnFinite.symm vT) (Finsupp.single ⟨t, ht⟩ 1) := by
      rw [finsuppBilin_single_right, finsuppBilin_single_right, Finsupp.sum_embDomain]; rfl
    rw [hsum, finsuppBilin_equivFunOnFinite_symm_single hNegT, hATv]
  have huniq : ∀ δ₁ δ₂ : ι →₀ 𝕜,
      (δ₁.support : Set ι) ⊆ (T : Set ι) →
      (∀ t ∈ T, A.finsuppBilin δ₁ (Finsupp.single t 1) = b t) →
      (δ₂.support : Set ι) ⊆ (T : Set ι) →
      (∀ t ∈ T, A.finsuppBilin δ₂ (Finsupp.single t 1) = b t) → δ₁ = δ₂ := by
    intro δ₁ δ₂ h1s h1b h2s h2b
    by_contra hne
    have hdiff_supp : ((δ₁ - δ₂).support : Set ι) ⊆ (T : Set ι) := by
      refine Set.Subset.trans (mod_cast Finsupp.support_sub) ?_
      rw [Finset.coe_union]; exact Set.union_subset h1s h2s
    have hlt := hNegT_set.finsuppBilin_self_neg hdiff_supp (sub_ne_zero.mpr hne)
    have hzero : A.finsuppBilin (δ₁ - δ₂) (δ₁ - δ₂) = 0 := by
      rw [finsuppBilin_eq_sum_single_right, Finsupp.sum]
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have htT : t ∈ T := hdiff_supp ht
      simp only [map_sub, LinearMap.sub_apply, h1b t htT, h2b t htT, sub_self, mul_zero]
    exact hlt.ne hzero
  refine ⟨⟨δ₀, ⟨hδ₀_supp, hδ₀_eq⟩, fun δ hδ ↦ huniq δ δ₀ hδ.1 hδ.2 hδ₀_supp hδ₀_eq⟩, ?_⟩
  intro hOff hb δ hδs hδb
  refine hNegT_set.nonneg_of_forall_mem_nonpos hOff (fun j hj ↦ ?_) (fun t ht ↦ ?_)
  · rw [Finsupp.notMem_support_iff.mp fun hmem ↦ hj (hδs hmem)]
  · rw [hδb t ht]; exact hb t ht

end OrderedField

/-! ### Part 6: Du Val $A_2$ Chain versus Indefinite Blowup Lattice Witnesses -/

section Witnesses

/-- The $2 \times 2$ Du Val $A_2$ exceptional intersection matrix
$\begin{pmatrix} -2 & 1 \\ 1 & -2 \end{pmatrix}$ over a ring `R`. -/
def duValA2Matrix (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![-2, 1], ![1, -2]]

/-- Definitional formula for `Matrix.duValA2Matrix`. -/
theorem duValA2Matrix_def (R : Type*) [Ring R] :
    duValA2Matrix R = Matrix.of ![![-2, 1], ![1, -2]] := rfl

/-- `(0, 0)`-entry of `Matrix.duValA2Matrix`. -/
@[simp, grind =]
theorem duValA2Matrix_zero_zero (R : Type*) [Ring R] : duValA2Matrix R 0 0 = -2 := rfl

/-- `(0, 1)`-entry of `Matrix.duValA2Matrix`. -/
@[simp, grind =]
theorem duValA2Matrix_zero_one (R : Type*) [Ring R] : duValA2Matrix R 0 1 = 1 := rfl

/-- `(1, 0)`-entry of `Matrix.duValA2Matrix`. -/
@[simp, grind =]
theorem duValA2Matrix_one_zero (R : Type*) [Ring R] : duValA2Matrix R 1 0 = 1 := rfl

/-- `(1, 1)`-entry of `Matrix.duValA2Matrix`. -/
@[simp, grind =]
theorem duValA2Matrix_one_one (R : Type*) [Ring R] : duValA2Matrix R 1 1 = -2 := rfl

/-- The Du Val $A_2$ intersection matrix is symmetric. -/
theorem isSymm_duValA2Matrix (R : Type*) [Ring R] : (duValA2Matrix R).IsSymm :=
  IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl

/-- Over an ordered ring with `0 ≤ 1`, the Du Val $A_2$ matrix is off-diagonally nonnegative. -/
theorem isOffDiagNonneg_duValA2Matrix (R : Type*) [Ring R] [PartialOrder R] [ZeroLEOneClass R] :
    (duValA2Matrix R).IsOffDiagNonneg := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact zero_le_one
  · exact zero_le_one
  · exact (hij rfl).elim

/-- Over a nontrivial ordered ring with `0 < 1`, all pairs of indices in `Fin 2` are
intersection-connected in `Set.univ` with respect to `duValA2Matrix R`. -/
theorem intersectionConnectedIn_duValA2Matrix {R : Type*} [Ring R] [PartialOrder R]
    [ZeroLEOneClass R] [Nontrivial R] (i j : Fin 2) :
    (duValA2Matrix R).IntersectionConnectedIn Set.univ i j := by
  refine ⟨Set.mem_univ i, Set.mem_univ j, ?_⟩
  fin_cases i <;> fin_cases j
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ⟨Set.mem_univ 0, Set.mem_univ 1, by decide, zero_lt_one⟩
  · exact Relation.ReflTransGen.single ⟨Set.mem_univ 1, Set.mem_univ 0, by decide, zero_lt_one⟩
  · exact Relation.ReflTransGen.refl

/-- Over any strictly ordered commutative ring `R`, `duValA2Matrix R` is globally negative definite
(`IsNegDefOn Set.univ`), since $\langle x, x \rangle = -(x_0 - x_1)^2 - x_0^2 - x_1^2 < 0$ for
`(x_0, x_1) ≠ (0, 0)`. -/
theorem isNegDefOn_duValA2Matrix (R : Type*) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] :
    (duValA2Matrix R).IsNegDefOn Set.univ := by
  refine ⟨fun i _ j _ ↦ by fin_cases i <;> fin_cases j <;> rfl, fun x _ hx ↦ ?_⟩
  rw [finsuppBilin_apply, Finsupp.sum_fintype _ _ (by intro; simp)]
  have hrow (i : Fin 2) :
      (x.sum fun j yj ↦ x i * duValA2Matrix R i j * yj) =
        x i * duValA2Matrix R i 0 * x 0 + x i * duValA2Matrix R i 1 * x 1 := by
    rw [Finsupp.sum_fintype _ _ (by intro; simp), Fin.sum_univ_two]
  rw [Fin.sum_univ_two, hrow 0, hrow 1, duValA2Matrix_zero_zero, duValA2Matrix_zero_one,
    duValA2Matrix_one_zero, duValA2Matrix_one_one]
  have heq :
      x 0 * (-2) * x 0 + x 0 * 1 * x 1 + (x 1 * 1 * x 0 + x 1 * (-2) * x 1) =
        -(x 0 - x 1) ^ 2 - x 0 ^ 2 - x 1 ^ 2 := by ring
  rw [heq]
  have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h0; apply hx; ext i; fin_cases i <;> simp [h0]
  rcases hx01 with hne | hne
  · linarith [sq_pos_of_ne_zero hne, sq_nonneg (x 0 - x 1), sq_nonneg (x 1)]
  · linarith [sq_pos_of_ne_zero hne, sq_nonneg (x 0 - x 1), sq_nonneg (x 0)]

/-- Exact inverse formula for `duValA2Matrix 𝕜` with entries `-2/3` and `-1/3` over any field of
characteristic zero. -/
theorem inv_duValA2Matrix (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    (duValA2Matrix 𝕜)⁻¹ = Matrix.of ![![(-2 / 3 : 𝕜), -1 / 3], ![-1 / 3, -2 / 3]] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Every entry of `(duValA2Matrix 𝕜)⁻¹` over a linearly ordered field `𝕜` equals `-2/3` or `-1/3`
and is strictly negative. -/
theorem inv_duValA2Matrix_apply_neg (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] :
    (duValA2Matrix 𝕜)⁻¹ 0 0 = -2 / 3 ∧
      (duValA2Matrix 𝕜)⁻¹ 0 1 = -1 / 3 ∧
      (duValA2Matrix 𝕜)⁻¹ 1 0 = -1 / 3 ∧
      (duValA2Matrix 𝕜)⁻¹ 1 1 = -2 / 3 ∧
      ∀ i j : Fin 2, (duValA2Matrix 𝕜)⁻¹ i j < 0 := by
  rw [inv_duValA2Matrix]
  refine ⟨rfl, rfl, rfl, rfl, fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- The blown-up projective plane hyperbolic intersection matrix
$\begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$ over a ring `R`. -/
def blowupHyperbolicMatrix (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![1, 0], ![0, -1]]

/-- Definitional formula for `Matrix.blowupHyperbolicMatrix`. -/
theorem blowupHyperbolicMatrix_def (R : Type*) [Ring R] :
    blowupHyperbolicMatrix R = Matrix.of ![![1, 0], ![0, -1]] := rfl

/-- `(0, 0)`-entry of `Matrix.blowupHyperbolicMatrix`. -/
@[simp, grind =]
theorem blowupHyperbolicMatrix_zero_zero (R : Type*) [Ring R] :
    blowupHyperbolicMatrix R 0 0 = 1 := rfl

/-- `(0, 1)`-entry of `Matrix.blowupHyperbolicMatrix`. -/
@[simp, grind =]
theorem blowupHyperbolicMatrix_zero_one (R : Type*) [Ring R] :
    blowupHyperbolicMatrix R 0 1 = 0 := rfl

/-- `(1, 0)`-entry of `Matrix.blowupHyperbolicMatrix`. -/
@[simp, grind =]
theorem blowupHyperbolicMatrix_one_zero (R : Type*) [Ring R] :
    blowupHyperbolicMatrix R 1 0 = 0 := rfl

/-- `(1, 1)`-entry of `Matrix.blowupHyperbolicMatrix`. -/
@[simp, grind =]
theorem blowupHyperbolicMatrix_one_one (R : Type*) [Ring R] :
    blowupHyperbolicMatrix R 1 1 = -1 := rfl

/-- `Matrix.blowupHyperbolicMatrix` is symmetric. -/
theorem isSymm_blowupHyperbolicMatrix (R : Type*) [Ring R] :
    (blowupHyperbolicMatrix R).IsSymm :=
  IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl

/-- `Matrix.blowupHyperbolicMatrix` is off-diagonally nonnegative. -/
theorem isOffDiagNonneg_blowupHyperbolicMatrix (R : Type*) [Ring R] [PartialOrder R] :
    (blowupHyperbolicMatrix R).IsOffDiagNonneg := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact le_rfl
  · exact le_rfl
  · exact (hij rfl).elim

/-- Over any strictly ordered commutative ring `R`, `blowupHyperbolicMatrix R` is negative definite
on the exceptional singleton `{1}`. -/
theorem isNegDefOn_singleton_one_blowupHyperbolicMatrix (R : Type*) [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    (blowupHyperbolicMatrix R).IsNegDefOn {(1 : Fin 2)} := by
  refine ⟨fun i hi j hj ↦ by rw [Set.mem_singleton_iff.mp hi, Set.mem_singleton_iff.mp hj],
    fun x hxS hx ↦ ?_⟩
  have hx0 : x 0 = 0 := by
    by_contra hne0
    have hmem : (0 : Fin 2) ∈ ({(1 : Fin 2)} : Set (Fin 2)) :=
      hxS (Finsupp.mem_support_iff.mpr hne0)
    simp at hmem
  have hx1 : x 1 ≠ 0 := fun h1 ↦ hx (by ext i; fin_cases i <;> simp [hx0, h1])
  rw [finsuppBilin_apply, Finsupp.sum_fintype _ _ (by intro; simp), Fin.sum_univ_two,
    Finsupp.sum_fintype _ _ (by intro; simp), Fin.sum_univ_two,
    Finsupp.sum_fintype _ _ (by intro; simp), Fin.sum_univ_two]
  simp only [hx0, zero_mul, add_zero, zero_add, blowupHyperbolicMatrix_one_zero, mul_zero,
    blowupHyperbolicMatrix_one_one, mul_neg, mul_one]
  linarith [mul_self_pos.mpr hx1]

/-- Over any strictly ordered commutative ring `R`, `blowupHyperbolicMatrix R` is *not* globally
negative definite on `Set.univ` because $\langle e_0, e_0 \rangle = 1 > 0$. -/
theorem not_isNegDefOn_univ_blowupHyperbolicMatrix (R : Type*) [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    ¬ (blowupHyperbolicMatrix R).IsNegDefOn Set.univ := fun hNeg ↦ by
  have hdiag : blowupHyperbolicMatrix R 0 0 < 0 := hNeg.diag_neg (Set.mem_univ 0)
  rw [blowupHyperbolicMatrix_zero_zero] at hdiag
  exact hdiag.not_gt zero_lt_one

/-- Sharpness of negative definiteness in the Negativity Lemma: for `blowupHyperbolicMatrix R` and
`D = -Finsupp.single 0 1`, all pairings `⟨D, e_i⟩` are nonpositive (`-1 ≤ 0` and `0 ≤ 0`), yet
`¬ (0 ≤ D)` since `D 0 = -1 < 0`. -/
theorem not_nonneg_blowupHyperbolic_counterexample (R : Type*) [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    let D : Fin 2 →₀ R := -Finsupp.single 0 1
    (∀ i : Fin 2, (blowupHyperbolicMatrix R).finsuppBilin D (Finsupp.single i 1) ≤ 0) ∧
      ¬ (0 ≤ D) := by
  dsimp only
  refine ⟨fun i ↦ ?_, fun hle ↦ ?_⟩
  · rw [map_neg, LinearMap.neg_apply, finsuppBilin_single_single, one_mul, mul_one, neg_nonpos]
    fin_cases i
    · change (0 : R) ≤ blowupHyperbolicMatrix R 0 0
      rw [blowupHyperbolicMatrix_zero_zero]; exact zero_le_one
    · change (0 : R) ≤ blowupHyperbolicMatrix R 0 1
      rw [blowupHyperbolicMatrix_zero_one]
  · have h0 : (0 : R) ≤ -(Finsupp.single (0 : Fin 2) (1 : R) 0) := hle 0
    rw [Finsupp.single_eq_same, neg_nonneg] at h0
    exact zero_lt_one.not_ge h0

/-- Nontrivial positive and negative witnesses for `Matrix.IsNegDefOn Set.univ` on `Fin 2` over `ℚ`:
`duValA2Matrix ℚ` is negative definite while `blowupHyperbolicMatrix ℚ` is not. -/
theorem exists_isNegDefOn_and_not_isNegDefOn_rat :
    (∃ A : Matrix (Fin 2) (Fin 2) ℚ, A.IsOffDiagNonneg ∧ A.IsNegDefOn Set.univ) ∧
      (∃ B : Matrix (Fin 2) (Fin 2) ℚ, B.IsOffDiagNonneg ∧ ¬ B.IsNegDefOn Set.univ) :=
  ⟨⟨duValA2Matrix ℚ, isOffDiagNonneg_duValA2Matrix ℚ, isNegDefOn_duValA2Matrix ℚ⟩,
    ⟨blowupHyperbolicMatrix ℚ, isOffDiagNonneg_blowupHyperbolicMatrix ℚ,
      not_isNegDefOn_univ_blowupHyperbolicMatrix ℚ⟩⟩

/-- Nontrivial positive and negative witnesses for `Matrix.IsNegDefOn Set.univ` on `Fin 2` over `ℝ`:
`duValA2Matrix ℝ` is negative definite while `blowupHyperbolicMatrix ℝ` is not. -/
theorem exists_isNegDefOn_and_not_isNegDefOn_real :
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsOffDiagNonneg ∧ A.IsNegDefOn Set.univ) ∧
      (∃ B : Matrix (Fin 2) (Fin 2) ℝ, B.IsOffDiagNonneg ∧ ¬ B.IsNegDefOn Set.univ) :=
  ⟨⟨duValA2Matrix ℝ, isOffDiagNonneg_duValA2Matrix ℝ, isNegDefOn_duValA2Matrix ℝ⟩,
    ⟨blowupHyperbolicMatrix ℝ, isOffDiagNonneg_blowupHyperbolicMatrix ℝ,
      not_isNegDefOn_univ_blowupHyperbolicMatrix ℝ⟩⟩

/-- Nontrivial positive and negative witnesses for `Matrix.IsOffDiagNonneg` on `Fin 2` over `ℚ`:
`duValA2Matrix ℚ` is off-diagonally nonnegative while `-duValA2Matrix ℚ` is not. -/
theorem exists_isOffDiagNonneg_and_not_isOffDiagNonneg_rat :
    (∃ A : Matrix (Fin 2) (Fin 2) ℚ, A.IsOffDiagNonneg) ∧
      (∃ B : Matrix (Fin 2) (Fin 2) ℚ, ¬ B.IsOffDiagNonneg) := by
  refine ⟨⟨duValA2Matrix ℚ, isOffDiagNonneg_duValA2Matrix ℚ⟩, ⟨-duValA2Matrix ℚ, fun h ↦ ?_⟩⟩
  have h01 : (0 : ℚ) ≤ (-duValA2Matrix ℚ) 0 1 := h (by decide)
  norm_num [duValA2Matrix] at h01

/-- Nontrivial positive and negative witnesses for `Matrix.IntersectionConnectedIn` on `Fin 2` over
`ℚ`: `0` and `1` are connected under `duValA2Matrix ℚ` and disconnected under
`blowupHyperbolicMatrix ℚ`. -/
theorem exists_intersectionConnectedIn_and_not_rat :
    (∃ A : Matrix (Fin 2) (Fin 2) ℚ, A.IntersectionConnectedIn Set.univ 0 1) ∧
      (∃ B : Matrix (Fin 2) (Fin 2) ℚ, ¬ B.IntersectionConnectedIn Set.univ 0 1) := by
  refine ⟨⟨duValA2Matrix ℚ, intersectionConnectedIn_duValA2Matrix 0 1⟩,
    ⟨blowupHyperbolicMatrix ℚ, ?_⟩⟩
  rintro ⟨-, -, hrel⟩
  cases Relation.ReflTransGen.cases_head hrel with
  | inl h01 => exact Fin.zero_ne_one h01
  | inr hex =>
    rcases hex with ⟨u, ⟨-, -, h0u, hpos⟩, -⟩
    fin_cases u
    · exact h0u rfl
    · change (0 : ℚ) < blowupHyperbolicMatrix ℚ 0 1 at hpos
      rw [blowupHyperbolicMatrix_zero_one] at hpos
      exact lt_irrefl 0 hpos

end Witnesses

end Matrix
