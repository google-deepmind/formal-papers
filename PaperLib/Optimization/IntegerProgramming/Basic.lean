module

public import TauCeti.Analysis.Convex.Polyhedron.Extreme
public import TauCeti.Analysis.Convex.Polyhedron.Rational.Basic
public import TauCeti.Analysis.Convex.Recession.Basic

import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Rational Polyhedra, Mixed-Integer Hulls, and Algebraic Farkas Duality

This module develops foundational structures and duality results for linear and mixed-integer
programming in finite-dimensional coordinate spaces:

- Integer points (`intPoints`), mixed-integer points (`mixedIntPoints`), integer hulls
  (`integerHull`), and mixed-integer hulls (`mixedIntegerHull`) with respect to the standard
  integral lattice `(Int.castAddHom ℝ).compLeft n` and its upstream witness
  `TauCeti.Toric.isIntegralLattice_intCast_compLeft n`.
- Matrix half-space polyhedra `A.halfspacePolyhedron b = {x | A *ᵥ x ≤ b}`, their convexity,
  closedness, active-constraint extreme-point characterization, and recession cone.
- Equivalence between
  `TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) P`,
  rational matrix half-space presentations, and integer matrix half-space presentations obtained by
  clearing denominators row by row, together with half-space, hyperplane, and coordinate-box
  constructors, as well as non-closedness and non-polyhedrality of the open unit cube `(0, 1)^n`
  for nonempty `n`.
- The Fourier–Motzkin feasibility alternative (`Matrix.exists_mulVec_le_iff_not_exists_dual`,
  `Matrix.xor_exists_mulVec_le`) and homogeneous and affine Farkas lemmas
  (`Matrix.farkas_homogeneous`, `Matrix.farkas_affine`) over any linearly ordered field `K`.
- Nontrivial separation witnesses for `intPoints` and `TauCeti.IsRationalPolyhedron` on
  `Fin 2 → ℝ`.

## Main declarations

- `intPoints`, `mixedIntPoints`, `integerHull`, `mixedIntegerHull`: pure and mixed-integer point
  sets and their convex hulls in `n → ℝ`.
- `Matrix.halfspacePolyhedron`, `Matrix.mem_extremePoints_halfspacePolyhedron_iff`,
  `Matrix.recessionCone_halfspacePolyhedron`: matrix half-space polyhedra, vertex characterization,
  and recession cones.
- `isRationalPolyhedron_iff_exists_rat_matrix`, `isRationalPolyhedron_iff_exists_int_matrix`,
  `not_isClosed_pi_Ioo_zero_one`, `pi_Ioo_zero_one_ne_halfspacePolyhedron`,
  `not_isRationalPolyhedron_pi_Ioo_zero_one`: characterizations of rational polyhedra in `n → ℝ`
  by rational and integral linear systems, and open-cube separation for nonempty `n`.
- `Matrix.exists_mulVec_le_iff_not_exists_dual`, `Matrix.xor_exists_mulVec_le`: Fourier–Motzkin
  feasibility alternative over any linearly ordered field.
- `Matrix.farkas_homogeneous`, `Matrix.farkas_affine`: homogeneous and affine Farkas duality over
  any linearly ordered field.
-/

@[expose] public section

/-! ### Integer points, mixed-integer points, and convex hulls -/

section Hulls

/-- The set of integer lattice points `(n → ℤ)` embedded coordinatewise inside `n → ℝ`. -/
def intPoints (n : Type*) : Set (n → ℝ) :=
  Set.range ((Int.castAddHom ℝ).compLeft n)

/-- Definitional equality for `intPoints`. -/
lemma intPoints_def (n : Type*) :
    intPoints n = Set.range ((Int.castAddHom ℝ).compLeft n) :=
  rfl

/-- Membership in `intPoints n` means every coordinate lies in the image of `ℤ` in `ℝ`. -/
@[grind =]
lemma mem_intPoints_iff {n : Type*} {x : n → ℝ} :
    x ∈ intPoints n ↔ ∀ i, ∃ z : ℤ, (z : ℝ) = x i := by
  refine ⟨fun ⟨z, hz⟩ i ↦ ⟨z i, by rw [← hz]; rfl⟩, fun hx ↦ ?_⟩
  choose z hz using hx
  exact ⟨z, funext hz⟩

/-- Any coordinatewise integer-cast vector belongs to `intPoints n`. -/
@[simp]
lemma intCast_mem_intPoints {n : Type*} (z : n → ℤ) :
    (fun i ↦ (z i : ℝ)) ∈ intPoints n :=
  ⟨z, rfl⟩

/-- The zero vector belongs to `intPoints n`. -/
@[simp]
lemma zero_mem_intPoints {n : Type*} :
    (0 : n → ℝ) ∈ intPoints n :=
  ⟨0, map_zero ((Int.castAddHom ℝ).compLeft n)⟩

/-- `intPoints n` is closed under vector addition. -/
lemma add_mem_intPoints {n : Type*} {x y : n → ℝ}
    (hx : x ∈ intPoints n) (hy : y ∈ intPoints n) :
    x + y ∈ intPoints n := by
  rcases hx with ⟨zx, rfl⟩
  rcases hy with ⟨zy, rfl⟩
  exact ⟨zx + zy, map_add ((Int.castAddHom ℝ).compLeft n) zx zy⟩

/-- `intPoints n` is closed under negation. -/
lemma neg_mem_intPoints {n : Type*} {x : n → ℝ} (hx : x ∈ intPoints n) :
    -x ∈ intPoints n := by
  rcases hx with ⟨z, rfl⟩
  exact ⟨-z, map_neg ((Int.castAddHom ℝ).compLeft n) z⟩

/-- `intPoints n` is closed under subtraction. -/
lemma sub_mem_intPoints {n : Type*} {x y : n → ℝ}
    (hx : x ∈ intPoints n) (hy : y ∈ intPoints n) :
    x - y ∈ intPoints n := by
  rcases hx with ⟨zx, rfl⟩
  rcases hy with ⟨zy, rfl⟩
  exact ⟨zx - zy, map_sub ((Int.castAddHom ℝ).compLeft n) zx zy⟩

/-- `intPoints n` is closed under integer scalar multiplication. -/
lemma zsmul_mem_intPoints {n : Type*} {x : n → ℝ} (hx : x ∈ intPoints n) (k : ℤ) :
    k • x ∈ intPoints n := by
  rcases hx with ⟨z, rfl⟩
  exact ⟨k • z, map_zsmul ((Int.castAddHom ℝ).compLeft n) k z⟩

/-- A vector `x : n → ℝ` lies in `intPoints n` if and only if every coordinate equals its integer
floor. -/
theorem mem_intPoints_iff_floor_eq {n : Type*} {x : n → ℝ} :
    x ∈ intPoints n ↔ ∀ i, (⌊x i⌋ : ℝ) = x i := by
  rw [mem_intPoints_iff]
  refine forall_congr' fun i ↦ ⟨fun ⟨z, hz⟩ ↦ ?_, fun h ↦ ⟨⌊x i⌋, h⟩⟩
  rw [← hz, Int.floor_intCast]

/-- A vector `x : n → ℝ` lies in `intPoints n` if and only if every coordinate has zero fractional
part. -/
theorem mem_intPoints_iff_fract_eq_zero {n : Type*} {x : n → ℝ} :
    x ∈ intPoints n ↔ ∀ i, Int.fract (x i) = 0 := by
  simp only [mem_intPoints_iff, Int.fract_eq_zero_iff, Set.mem_range]

/-- The set of mixed-integer points in `n → ℝ` required to take integer values on coordinates in
`I : Set n`. -/
def mixedIntPoints {n : Type*} (I : Set n) : Set (n → ℝ) :=
  {x | ∀ i ∈ I, ∃ z : ℤ, (z : ℝ) = x i}

/-- Definitional equality for `mixedIntPoints`. -/
lemma mixedIntPoints_def {n : Type*} (I : Set n) :
    mixedIntPoints I = {x | ∀ i ∈ I, ∃ z : ℤ, (z : ℝ) = x i} :=
  rfl

/-- Membership in `mixedIntPoints I` means every coordinate in `I` lies in the image of `ℤ` in
`ℝ`. -/
@[simp, grind =]
lemma mem_mixedIntPoints_iff {n : Type*} {I : Set n} {x : n → ℝ} :
    x ∈ mixedIntPoints I ↔ ∀ i ∈ I, ∃ z : ℤ, (z : ℝ) = x i :=
  Iff.rfl

/-- Requiring integrality on all coordinates recovers `intPoints n`. -/
@[simp]
lemma mixedIntPoints_univ (n : Type*) :
    mixedIntPoints (Set.univ : Set n) = intPoints n := by
  ext x
  simp [mem_intPoints_iff]

/-- Requiring integrality on no coordinates gives the whole space `n → ℝ`. -/
@[simp]
lemma mixedIntPoints_empty (n : Type*) :
    mixedIntPoints (∅ : Set n) = Set.univ := by
  ext x
  simp

/-- Enlarging the set of integer-constrained coordinates shrinks `mixedIntPoints`. -/
lemma mixedIntPoints_anti {n : Type*} {I J : Set n} (h : I ⊆ J) :
    mixedIntPoints J ⊆ mixedIntPoints I :=
  fun _ hx i hi ↦ hx i (h hi)

/-- The integer hull $\mathrm{conv}(P \cap \mathbb{Z}^n)$ of a set $P \subseteq \mathbb{R}^n$. -/
def integerHull {n : Type*} (P : Set (n → ℝ)) : Set (n → ℝ) :=
  convexHull ℝ (P ∩ intPoints n)

/-- Definitional equality for `integerHull`. -/
lemma integerHull_def {n : Type*} (P : Set (n → ℝ)) :
    integerHull P = convexHull ℝ (P ∩ intPoints n) :=
  rfl

/-- The integer hull of any set is convex. -/
theorem convex_integerHull {n : Type*} (P : Set (n → ℝ)) :
    Convex ℝ (integerHull P) :=
  convex_convexHull ℝ (P ∩ intPoints n)

/-- Every integer point of `P` belongs to `integerHull P`. -/
lemma inter_intPoints_subset_integerHull {n : Type*} (P : Set (n → ℝ)) :
    P ∩ intPoints n ⊆ integerHull P :=
  subset_convexHull ℝ (P ∩ intPoints n)

/-- For a convex set `P`, its integer hull is contained in `P`. -/
theorem integerHull_subset_of_convex {n : Type*} {P : Set (n → ℝ)} (hP : Convex ℝ P) :
    integerHull P ⊆ P :=
  convexHull_min Set.inter_subset_left hP

/-- `integerHull` is monotone with respect to set inclusion. -/
lemma integerHull_mono {n : Type*} {P Q : Set (n → ℝ)} (h : P ⊆ Q) :
    integerHull P ⊆ integerHull Q :=
  convexHull_mono (Set.inter_subset_inter_left _ h)

/-- The integer hull of the empty set is empty. -/
@[simp]
lemma integerHull_empty {n : Type*} :
    integerHull (∅ : Set (n → ℝ)) = ∅ := by
  simp [integerHull]

/-- `integerHull P` is nonempty if and only if `P` contains an integer point. -/
@[simp]
lemma integerHull_nonempty_iff {n : Type*} {P : Set (n → ℝ)} :
    (integerHull P).Nonempty ↔ (P ∩ intPoints n).Nonempty :=
  convexHull_nonempty_iff

/-- The mixed-integer hull of `P` with respect to integer-constrained coordinates `I : Set n`. -/
def mixedIntegerHull {n : Type*} (I : Set n) (P : Set (n → ℝ)) : Set (n → ℝ) :=
  convexHull ℝ (P ∩ mixedIntPoints I)

/-- Definitional equality for `mixedIntegerHull`. -/
lemma mixedIntegerHull_def {n : Type*} (I : Set n) (P : Set (n → ℝ)) :
    mixedIntegerHull I P = convexHull ℝ (P ∩ mixedIntPoints I) :=
  rfl

/-- When all coordinates are constrained to be integral, `mixedIntegerHull` coincides with
`integerHull`. -/
@[simp]
lemma mixedIntegerHull_univ {n : Type*} (P : Set (n → ℝ)) :
    mixedIntegerHull (Set.univ : Set n) P = integerHull P := by
  simp [mixedIntegerHull, integerHull]

/-- The mixed-integer hull of any set is convex. -/
theorem convex_mixedIntegerHull {n : Type*} (I : Set n) (P : Set (n → ℝ)) :
    Convex ℝ (mixedIntegerHull I P) :=
  convex_convexHull ℝ (P ∩ mixedIntPoints I)

/-- Every mixed-integer point of `P` belongs to `mixedIntegerHull I P`. -/
lemma inter_mixedIntPoints_subset_mixedIntegerHull {n : Type*} (I : Set n) (P : Set (n → ℝ)) :
    P ∩ mixedIntPoints I ⊆ mixedIntegerHull I P :=
  subset_convexHull ℝ (P ∩ mixedIntPoints I)

/-- For a convex set `P`, its mixed-integer hull is contained in `P`. -/
theorem mixedIntegerHull_subset_of_convex {n : Type*} {I : Set n} {P : Set (n → ℝ)}
    (hP : Convex ℝ P) :
    mixedIntegerHull I P ⊆ P :=
  convexHull_min Set.inter_subset_left hP

/-- `mixedIntegerHull I` is monotone with respect to set inclusion. -/
lemma mixedIntegerHull_mono {n : Type*} {I : Set n} {P Q : Set (n → ℝ)} (h : P ⊆ Q) :
    mixedIntegerHull I P ⊆ mixedIntegerHull I Q :=
  convexHull_mono (Set.inter_subset_inter_left _ h)

/-- The mixed-integer hull of the empty set is empty. -/
@[simp]
lemma mixedIntegerHull_empty {n : Type*} (I : Set n) :
    mixedIntegerHull I (∅ : Set (n → ℝ)) = ∅ := by
  simp [mixedIntegerHull]

/-- `mixedIntegerHull I P` is nonempty if and only if `P` contains a point in `mixedIntPoints I`. -/
@[simp]
lemma mixedIntegerHull_nonempty_iff {n : Type*} {I : Set n} {P : Set (n → ℝ)} :
    (mixedIntegerHull I P).Nonempty ↔ (P ∩ mixedIntPoints I).Nonempty :=
  convexHull_nonempty_iff

end Hulls

/-! ### Matrix half-space polyhedra -/

namespace Matrix

/-- The half-space polyhedron $\{x \in \mathbb{R}^n \mid A x \le b\}$ defined by a real matrix
`A : Matrix m n ℝ` and right-hand side `b : m → ℝ`. -/
def halfspacePolyhedron {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) : Set (n → ℝ) :=
  {x | A *ᵥ x ≤ b}

/-- Definitional equality for `Matrix.halfspacePolyhedron`. -/
lemma halfspacePolyhedron_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    A.halfspacePolyhedron b = {x | A *ᵥ x ≤ b} :=
  rfl

/-- Membership in `A.halfspacePolyhedron b` holds if and only if `A *ᵥ x ≤ b`. -/
@[simp, grind =]
lemma mem_halfspacePolyhedron_iff {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {x : n → ℝ} :
    x ∈ A.halfspacePolyhedron b ↔ A *ᵥ x ≤ b :=
  Iff.rfl

/-- `A.halfspacePolyhedron b` expressed as `TauCeti.polyhedron` for the negated row functionals
and negated right-hand side. -/
theorem halfspacePolyhedron_eq_tauCeti_polyhedron {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) :
    A.halfspacePolyhedron b =
      TauCeti.polyhedron (fun i ↦ -(LinearMap.proj i ∘ₗ A.mulVecLin)) (-b) := by
  ext x
  simp [TauCeti.mem_polyhedron, Pi.le_def]

/-- Every matrix half-space polyhedron is convex. -/
theorem convex_halfspacePolyhedron {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    Convex ℝ (A.halfspacePolyhedron b) := by
  rw [A.halfspacePolyhedron_eq_tauCeti_polyhedron b]
  exact TauCeti.convex_polyhedron

/-- Every matrix half-space polyhedron is closed in the product topology on `n → ℝ`. -/
theorem isClosed_halfspacePolyhedron {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    IsClosed (A.halfspacePolyhedron b) := by
  have heq : A.halfspacePolyhedron b = ⋂ i : m, {x : n → ℝ | (A *ᵥ x) i ≤ b i} := by
    ext x
    simp [Pi.le_def]
  rw [heq]
  refine isClosed_iInter fun i ↦ ?_
  let ℓ : (n → ℝ) →L[ℝ] ℝ := ∑ j : n, A i j • ContinuousLinearMap.proj j
  have hℓ : (fun x : n → ℝ ↦ (A *ᵥ x) i) = ℓ := by
    ext x
    simp [ℓ, mulVec, dotProduct]
  exact isClosed_le (hℓ ▸ ℓ.continuous) continuous_const

/-- A point `x` of a finite-row half-space polyhedron `{x | A *ᵥ x ≤ b}` is an extreme point if
and only if `0` is the only vector annihilated by every row of `A` active at `x`. -/
theorem mem_extremePoints_halfspacePolyhedron_iff {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} :
    x ∈ Set.extremePoints ℝ (A.halfspacePolyhedron b) ↔
      x ∈ A.halfspacePolyhedron b ∧
        ∀ w : n → ℝ, (∀ i : m, (A *ᵥ x) i = b i → (A *ᵥ w) i = 0) → w = 0 := by
  rw [A.halfspacePolyhedron_eq_tauCeti_polyhedron b, TauCeti.mem_extremePoints_polyhedron_iff,
    ← A.halfspacePolyhedron_eq_tauCeti_polyhedron b]
  simp only [TauCeti.mem_activeSet, LinearMap.neg_apply, LinearMap.coe_comp, LinearMap.coe_proj,
    Function.comp_apply, mulVecLin_apply, Pi.neg_apply, neg_inj, neg_eq_zero]

/-- The recession cone of a nonempty half-space polyhedron `A.halfspacePolyhedron b` is the
homogeneous half-space cone `A.halfspacePolyhedron 0`. -/
theorem recessionCone_halfspacePolyhedron {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} (hne : (A.halfspacePolyhedron b).Nonempty) :
    (Set.recessionCone ℝ (A.halfspacePolyhedron b) : Set (n → ℝ)) = A.halfspacePolyhedron 0 := by
  let g : m → ((n → ℝ) →ᵃ[ℝ] ℝ) := fun i ↦
    (LinearMap.proj i ∘ₗ A.mulVecLin).toAffineMap - AffineMap.const ℝ (n → ℝ) (b i)
  have hcarrier : A.halfspacePolyhedron b = {x : n → ℝ | ∀ i, g i x ≤ 0} := by
    ext x
    simp [g, Pi.le_def]
  rw [hcarrier, Set.recessionCone_setOf_forall_eq g (hcarrier ▸ hne)]
  ext v
  simp [g, Pi.le_def]

end Matrix

/-! ### Rational polyhedra and rational/integer matrix presentations -/

section RationalPolyhedra

/-- Coordinate projections on `n → ℝ` are rational functionals for the standard integral
lattice. -/
private lemma isRationalFunctional_proj {n : Type*} [Finite n] (j : n) :
    TauCeti.Toric.IsRationalFunctional (TauCeti.Toric.isIntegralLattice_intCast_compLeft n)
      (LinearMap.proj j : Module.Dual ℝ (n → ℝ)) := by
  have hchar : (LinearMap.proj j : Module.Dual ℝ (n → ℝ)) =
      (TauCeti.Toric.isIntegralLattice_intCast_compLeft n).realCharacter
        (LinearMap.proj j : Module.Dual ℤ (n → ℤ)).toAddMonoidHom :=
    (TauCeti.Toric.isIntegralLattice_intCast_compLeft n).eq_realCharacter fun _ ↦ rfl
  rw [hchar]
  exact TauCeti.Toric.IsRationalFunctional.realCharacter
    (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) (LinearMap.proj j)

/-- A rational linear combination of coordinate projections is a rational functional for the
standard integral lattice. -/
private lemma isRationalFunctional_sum_rat_smul_proj {n : Type*} [Fintype n] (a : n → ℚ) :
    TauCeti.Toric.IsRationalFunctional (TauCeti.Toric.isIntegralLattice_intCast_compLeft n)
      (∑ j : n, (a j : ℝ) • (LinearMap.proj j : Module.Dual ℝ (n → ℝ))) :=
  TauCeti.Toric.IsRationalFunctional.sum Finset.univ _ fun j _ ↦
    (isRationalFunctional_proj j).rat_smul (a j)

/-- Every rational functional for the standard integral lattice is given by dot product with a
rational vector `a : n → ℚ`. -/
private lemma exists_rat_dotProduct_of_isRationalFunctional {n : Type*} [Fintype n]
    {f : Module.Dual ℝ (n → ℝ)}
    (hf : TauCeti.Toric.IsRationalFunctional
      (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) f) :
    ∃ a : n → ℚ, ∀ x : n → ℝ, f x = (fun j ↦ (a j : ℝ)) ⬝ᵥ x := by
  classical
  choose a ha using fun j : n ↦ hf.exists_rat_apply (Pi.single j 1)
  refine ⟨a, fun x ↦ ?_⟩
  have hsingle (j : n) :
      ((Int.castAddHom ℝ).compLeft n) (Pi.single j 1) = Pi.single j (1 : ℝ) := by
    ext k
    simp [Pi.single_apply, apply_ite]
  conv_lhs => rw [pi_eq_sum_univ' x]
  rw [map_sum]
  simp only [dotProduct, map_smul, hsingle] at ha ⊢
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ha j, smul_eq_mul, mul_comm]

/-- A finite half-space system with rational matrix `A : Matrix m n ℚ` and rational right-hand
side `b : m → ℚ` cuts out a rational polyhedron in `n → ℝ`. -/
theorem isRationalPolyhedron_rat_halfspacePolyhedron {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℚ) (b : m → ℚ) :
    TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n)
      ((A.map (Rat.cast : ℚ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))) := by
  let ℓ (i : m) : (n → ℝ) →L[ℝ] ℝ :=
    ∑ j : n, (A i j : ℝ) • ContinuousLinearMap.proj j
  let g (i : m) : (n → ℝ) →ᴬ[ℝ] ℝ :=
    (ℓ i).toContinuousAffineMap - ContinuousAffineMap.const ℝ (n → ℝ) (b i : ℝ)
  have hlin (i : m) : (g i).toAffineMap.linear =
      ∑ j : n, (A i j : ℝ) • (LinearMap.proj j : Module.Dual ℝ (n → ℝ)) := by
    ext x
    have hv := AffineMap.linear_apply_vsub (g i).toAffineMap x 0
    simpa [g, ℓ] using hv
  have hg (i : m) : TauCeti.Toric.IsRationalFunctional
      (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) (g i).toAffineMap.linear := by
    rw [hlin i]
    exact isRationalFunctional_sum_rat_smul_proj (A i)
  have ho (i : m) : ∃ q : ℚ, g i 0 = (q : ℝ) :=
    ⟨-b i, by simp [g, ℓ]⟩
  convert TauCeti.isRationalPolyhedron_setOf_forall g hg ho using 1
  ext x
  simp [g, ℓ, Pi.le_def, Matrix.mulVec, dotProduct]

/-- A finite half-space system with integer matrix `A : Matrix m n ℤ` and integer right-hand
side `b : m → ℤ` cuts out a rational polyhedron in `n → ℝ`. -/
theorem isRationalPolyhedron_int_halfspacePolyhedron {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℤ) (b : m → ℤ) :
    TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n)
      ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))) := by
  have hA : A.map (Int.cast : ℤ → ℝ) =
      (A.map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℝ) := by
    ext i j
    simp
  have hb : (fun i ↦ (b i : ℝ)) = fun i ↦ ((b i : ℚ) : ℝ) := by
    ext i
    simp
  rw [hA, hb]
  exact isRationalPolyhedron_rat_halfspacePolyhedron (A.map (Int.cast : ℤ → ℚ)) (fun i ↦ (b i : ℚ))

/-- A subset `P` of `n → ℝ` is a rational polyhedron for the standard integral lattice if and only
if it admits a finite half-space presentation `A *ᵥ x ≤ b` with `A : Matrix (Fin k) n ℚ` and
`b : Fin k → ℚ`. -/
theorem isRationalPolyhedron_iff_exists_rat_matrix {n : Type*} [Fintype n] {P : Set (n → ℝ)} :
    TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) P ↔
      ∃ (k : ℕ) (A : Matrix (Fin k) n ℚ) (b : Fin k → ℚ),
        P = (A.map (Rat.cast : ℚ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)) := by
  refine ⟨fun hP ↦ ?_, fun ⟨k, A, b, hP⟩ ↦ hP ▸ isRationalPolyhedron_rat_halfspacePolyhedron A b⟩
  obtain ⟨Q, rfl, ho⟩ := TauCeti.isRationalPolyhedron_iff.mp hP
  choose a ha using fun i : Fin Q.numConstraints ↦
    exists_rat_dotProduct_of_isRationalFunctional (Q.rational_linear i)
  choose q hq using fun i : Fin Q.numConstraints ↦
    TauCeti.RationalAffinePolyhedron.hasRationalOffsets_iff.mp ho i
  refine ⟨Q.numConstraints, Matrix.of a, fun i ↦ -q i, ?_⟩
  ext x
  rw [TauCeti.RationalAffinePolyhedron.mem_carrier, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
  refine forall_congr' fun i ↦ ?_
  have heval : Q.inequality i x = (Q.inequality i).toAffineMap.linear x + Q.inequality i 0 := by
    simpa only [ContinuousAffineMap.coe_toAffineMap, vadd_eq_add, add_zero] using
      (Q.inequality i).toAffineMap.map_vadd 0 x
  rw [heval, ha i x, hq i]
  simp only [Matrix.mulVec, Matrix.map_apply, Matrix.of_apply, Rat.cast_neg]
  constructor <;> intro h <;> linarith

/-- A subset `P` of `n → ℝ` is a rational polyhedron for the standard integral lattice if and only
if it admits a finite half-space presentation `A *ᵥ x ≤ b` with integer matrix
`A : Matrix (Fin k) n ℤ` and integer right-hand side `b : Fin k → ℤ`. -/
theorem isRationalPolyhedron_iff_exists_int_matrix {n : Type*} [Fintype n] {P : Set (n → ℝ)} :
    TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) P ↔
      ∃ (k : ℕ) (A : Matrix (Fin k) n ℤ) (b : Fin k → ℤ),
        P = (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)) := by
  refine ⟨fun hP ↦ ?_, fun ⟨k, A, b, hP⟩ ↦ hP ▸ isRationalPolyhedron_int_halfspacePolyhedron A b⟩
  obtain ⟨k, A, b, rfl⟩ := isRationalPolyhedron_iff_exists_rat_matrix.mp hP
  let D : Fin k → ℕ := fun i ↦ (b i).den * ∏ j : n, (A i j).den
  have hD_pos (i : Fin k) : 0 < (D i : ℝ) := by
    exact_mod_cast mul_pos (b i).den_pos (Finset.prod_pos fun j _ ↦ (A i j).den_pos)
  have hscale (q : ℚ) (d : ℕ) (hd : q.den ∣ d) :
      ((q.num * (d / q.den : ℕ) : ℤ) : ℝ) = (d : ℝ) * (q : ℝ) := by
    have hmul : q.den * (d / q.den) = d := Nat.mul_div_cancel' hd
    have hq : (q.num : ℝ) = (q : ℝ) * (q.den : ℝ) := by
      rw [Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)]
    calc
      ((q.num * (d / q.den : ℕ) : ℤ) : ℝ) = (q.num : ℝ) * ((d / q.den : ℕ) : ℝ) := by push_cast; rfl
      _ = (q : ℝ) * ((q.den * (d / q.den) : ℕ) : ℝ) := by rw [hq, Nat.cast_mul, mul_assoc]
      _ = (d : ℝ) * (q : ℝ) := by rw [hmul, mul_comm]
  let A' : Matrix (Fin k) n ℤ :=
    Matrix.of fun i j ↦ (A i j).num * ((D i / (A i j).den : ℕ) : ℤ)
  let b' : Fin k → ℤ := fun i ↦ (b i).num * ((D i / (b i).den : ℕ) : ℤ)
  have hA' (i : Fin k) (j : n) : (A' i j : ℝ) = (D i : ℝ) * (A i j : ℝ) :=
    hscale (A i j) (D i)
      (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _)
  have hb' (i : Fin k) : (b' i : ℝ) = (D i : ℝ) * (b i : ℝ) :=
    hscale (b i) (D i) (dvd_mul_right _ _)
  refine ⟨k, A', b', ?_⟩
  ext x
  simp only [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Matrix.mulVec, dotProduct,
    Matrix.map_apply, hA', hb']
  refine forall_congr' fun i ↦ ?_
  have hsum : (∑ j : n, (D i : ℝ) * (A i j : ℝ) * x j) =
      (D i : ℝ) * ∑ j : n, (A i j : ℝ) * x j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
  rw [hsum]
  exact (mul_le_mul_iff_right₀ (hD_pos i)).symm

/-- A closed half-space defined by an integer normal vector `c : n → ℤ` and integer bound `k : ℤ`
is a rational polyhedron. -/
theorem isRationalPolyhedron_setOf_int_dotProduct_le {n : Type*} [Fintype n] (c : n → ℤ) (k : ℤ) :
    TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n)
      {x : n → ℝ | (fun i ↦ (c i : ℝ)) ⬝ᵥ x ≤ (k : ℝ)} := by
  convert isRationalPolyhedron_int_halfspacePolyhedron
    (Matrix.of fun (_ : Unit) j ↦ c j) (fun _ ↦ k) using 1
  ext x
  simp [Matrix.mulVec, Pi.le_def]

/-- An affine hyperplane defined by an integer normal vector `c : n → ℤ` and integer right-hand
side `k : ℤ` is a rational polyhedron. -/
theorem isRationalPolyhedron_setOf_int_dotProduct_eq {n : Type*} [Fintype n] (c : n → ℤ) (k : ℤ) :
    TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n)
      {x : n → ℝ | (fun i ↦ (c i : ℝ)) ⬝ᵥ x = (k : ℝ)} := by
  have heq : {x : n → ℝ | (fun i ↦ (c i : ℝ)) ⬝ᵥ x = (k : ℝ)} =
      {x : n → ℝ | (fun i ↦ (c i : ℝ)) ⬝ᵥ x ≤ (k : ℝ)} ∩
        {x : n → ℝ | (fun i ↦ ((-c) i : ℝ)) ⬝ᵥ x ≤ ((-k : ℤ) : ℝ)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Pi.neg_apply, Int.cast_neg]
    have hneg : (fun i ↦ -(c i : ℝ)) ⬝ᵥ x = -((fun i ↦ (c i : ℝ)) ⬝ᵥ x) :=
      neg_dotProduct (fun i ↦ (c i : ℝ)) x
    rw [hneg, neg_le_neg_iff]
    exact le_antisymm_iff
  rw [heq]
  exact (isRationalPolyhedron_setOf_int_dotProduct_le c k).inter
    (isRationalPolyhedron_setOf_int_dotProduct_le (-c) (-k))

/-- A coordinate box `[ℓ, u]` in `n → ℝ` with rational bounds `ℓ u : n → ℚ` is a rational
polyhedron. -/
theorem isRationalPolyhedron_pi_Icc_rat {n : Type*} [Finite n] (ℓ u : n → ℚ) :
    TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n)
      (Set.Icc (fun i ↦ (ℓ i : ℝ)) (fun i ↦ (u i : ℝ))) := by
  let coord (i : n) : (n → ℝ) →ᴬ[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).toContinuousAffineMap
  let g : n ⊕ n → ((n → ℝ) →ᴬ[ℝ] ℝ) :=
    Sum.elim (fun i ↦ ContinuousAffineMap.const ℝ (n → ℝ) (ℓ i : ℝ) - coord i)
      (fun i ↦ coord i - ContinuousAffineMap.const ℝ (n → ℝ) (u i : ℝ))
  have hg (j : n ⊕ n) : TauCeti.Toric.IsRationalFunctional
      (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) (g j).toAffineMap.linear := by
    cases j with
    | inl i =>
      have hlin : (g (Sum.inl i)).toAffineMap.linear = -(LinearMap.proj i) := by
        ext x
        simpa [g, coord] using AffineMap.linear_apply_vsub (g (Sum.inl i)).toAffineMap x 0
      rw [hlin]
      exact (isRationalFunctional_proj i).neg
    | inr i =>
      have hlin : (g (Sum.inr i)).toAffineMap.linear = LinearMap.proj i := by
        ext x
        simpa [g, coord] using AffineMap.linear_apply_vsub (g (Sum.inr i)).toAffineMap x 0
      rw [hlin]
      exact isRationalFunctional_proj i
  have ho (j : n ⊕ n) : ∃ q : ℚ, g j 0 = (q : ℝ) := by
    cases j with
    | inl i => exact ⟨ℓ i, by simp [g, coord]⟩
    | inr i => exact ⟨-u i, by simp [g, coord]⟩
  convert TauCeti.isRationalPolyhedron_setOf_forall g hg ho using 1
  ext x
  simp [g, coord, Sum.forall, Set.mem_Icc, Pi.le_def]

/-- A coordinate box `[ℓ, u]` in `n → ℝ` with integer bounds `ℓ u : n → ℤ` is a rational
polyhedron. -/
theorem isRationalPolyhedron_pi_Icc_int {n : Type*} [Finite n] (ℓ u : n → ℤ) :
    TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n)
      (Set.Icc (fun i ↦ (ℓ i : ℝ)) (fun i ↦ (u i : ℝ))) := by
  simpa only [Rat.cast_intCast] using
    isRationalPolyhedron_pi_Icc_rat (fun i ↦ (ℓ i : ℚ)) (fun i ↦ (u i : ℚ))

/-- For any nonempty index type `n`, the open unit cube `(0, 1)^n` is not closed in `n → ℝ`. -/
theorem not_isClosed_pi_Ioo_zero_one {n : Type*} [Nonempty n] :
    ¬ IsClosed (Set.pi Set.univ fun _ : n ↦ Set.Ioo (0 : ℝ) 1) := by
  intro hclosed
  obtain ⟨i⟩ := ‹Nonempty n›
  have hmem : (0 : n → ℝ) ∈ closure (Set.pi Set.univ fun _ : n ↦ Set.Ioo (0 : ℝ) 1) := by
    rw [closure_pi_set]
    intro j _
    rw [closure_Ioo zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  rw [hclosed.closure_eq] at hmem
  exact lt_irrefl (0 : ℝ) (hmem i (Set.mem_univ i)).1

/-- For any nonempty finite index type `n`, the open unit cube `(0, 1)^n` is not equal to any
matrix half-space polyhedron `A.halfspacePolyhedron b`. -/
theorem pi_Ioo_zero_one_ne_halfspacePolyhedron {m n : Type*} [Fintype n] [Nonempty n]
    (A : Matrix m n ℝ) (b : m → ℝ) :
    (Set.pi Set.univ fun _ : n ↦ Set.Ioo (0 : ℝ) 1) ≠ A.halfspacePolyhedron b :=
  fun h ↦ not_isClosed_pi_Ioo_zero_one (h ▸ A.isClosed_halfspacePolyhedron b)

/-- For any nonempty finite index type `n`, the open unit cube `(0, 1)^n` is not a rational
polyhedron for the standard integral lattice. -/
theorem not_isRationalPolyhedron_pi_Ioo_zero_one {n : Type*} [Finite n] [Nonempty n] :
    ¬ TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n)
      (Set.pi Set.univ fun _ : n ↦ Set.Ioo (0 : ℝ) 1) :=
  fun hP ↦ not_isClosed_pi_Ioo_zero_one hP.isRationalNormalPolyhedron.isClosed

end RationalPolyhedra

/-! ### Algebraic Farkas lemma and affine linear inequality duality -/

namespace Matrix

section Farkas

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Homogeneous Farkas lemma.** Over any linearly ordered field `K`, a vector `c : n → K` lies
in the nonnegative cone generated by the rows of `A : Matrix m n K` (`∃ u ≥ 0, Aᵀ *ᵥ u = c`) if
and only if `c ⬝ᵥ x ≤ 0` holds for every `x : n → K` satisfying `A *ᵥ x ≤ 0`. -/
theorem farkas_homogeneous {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n K) (c : n → K) :
    (∃ u : m → K, 0 ≤ u ∧ Aᵀ *ᵥ u = c) ↔ ∀ x : n → K, A *ᵥ x ≤ 0 → c ⬝ᵥ x ≤ 0 := by
  let a : m → Module.Dual K (n → K) := fun i ↦ LinearMap.proj i ∘ₗ A.mulVecLin
  let b : Empty → Module.Dual K (n → K) := Empty.elim
  let c' : Module.Dual K (n → K) :=
    { toFun := fun x ↦ c ⬝ᵥ x
      map_add' := dotProduct_add c
      map_smul' := fun r x ↦ by simp [dotProduct_smul] }
  have h := TauCeti.forall_apply_nonpos_iff_exists_sum_smul_add_sum_smul_eq a b c'
  rw [Iff.comm]
  refine Iff.trans ?_ (h.trans ?_)
  · exact ⟨fun hx d hd _ ↦ hx d hd, fun hx d hd ↦ hx d hd fun j ↦ j.elim⟩
  · refine ⟨fun ⟨u, hu, _, hsum⟩ ↦ ⟨u, hu, ?_⟩, fun ⟨u, hu, hAu⟩ ↦ ⟨u, hu, Empty.elim, ?_⟩⟩
    · classical
      ext j
      have hj := LinearMap.congr_fun hsum (Pi.single j (1 : K))
      simp only [a, b, c', LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, LinearMap.proj_apply, mulVecLin_apply, LinearMap.coe_mk,
        AddHom.coe_mk, smul_eq_mul, mulVec_single, dotProduct_single, mul_one] at hj
      simpa [mulVec, dotProduct, transpose_apply, mul_comm] using hj
    · ext x
      have hpair : u ⬝ᵥ (A *ᵥ x) = (Aᵀ *ᵥ u) ⬝ᵥ x := by
        rw [dotProduct_mulVec, ← mulVec_transpose]
      simpa [a, b, c', ← hAu, dotProduct] using hpair

/-- **Fourier–Motzkin feasibility alternative (equivalence form).** Over any linearly ordered
field `K`, the linear inequality system `D *ᵥ x ≤ d` is feasible (`∃ x, D *ᵥ x ≤ d`) if and only
if there does not exist a nonnegative multiplier vector `w ≥ 0` satisfying `Dᵀ *ᵥ w = 0` and
`w ⬝ᵥ d < 0`. -/
theorem exists_mulVec_le_iff_not_exists_dual {m n : Type*} [Fintype m] [Fintype n]
    (D : Matrix m n K) (d : m → K) :
    (∃ x : n → K, D *ᵥ x ≤ d) ↔ ¬ ∃ w : m → K, 0 ≤ w ∧ Dᵀ *ᵥ w = 0 ∧ w ⬝ᵥ d < 0 := by
  constructor
  · rintro ⟨x, hx⟩ ⟨w, hw, hDw, hwd⟩
    have hle : w ⬝ᵥ (D *ᵥ x) ≤ w ⬝ᵥ d :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx i) (hw i)
    rw [dotProduct_mulVec, ← mulVec_transpose, hDw, zero_dotProduct] at hle
    exact not_lt_of_ge hle hwd
  · intro hdual
    by_contra hno
    let B : Matrix m (n ⊕ Unit) K := Matrix.of fun i ↦ Sum.elim (D i) (fun _ ↦ -d i)
    let c : n ⊕ Unit → K := Sum.elim 0 (fun _ ↦ 1)
    have hhom : ∀ z : n ⊕ Unit → K, B *ᵥ z ≤ 0 → c ⬝ᵥ z ≤ 0 := by
      intro z hz
      let x : n → K := fun j ↦ z (Sum.inl j)
      let t : K := z (Sum.inr ())
      have hcz : c ⬝ᵥ z = t := by
        simp [c, t, dotProduct, Fintype.sum_sum_type]
      rw [hcz]
      by_contra ht
      have ht_pos : 0 < t := not_le.mp ht
      apply hno
      refine ⟨t⁻¹ • x, fun i ↦ ?_⟩
      have hi : (B *ᵥ z) i ≤ 0 := hz i
      simp only [B, mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        of_apply, Sum.elim_inl, Sum.elim_inr, neg_mul] at hi
      have hDx : (D *ᵥ x) i ≤ t * d i := by
        have hi' : (D *ᵥ x) i - t * d i ≤ 0 := by
          simpa [x, t, mulVec, dotProduct, sub_eq_add_neg, mul_comm] using hi
        exact sub_nonpos.mp hi'
      rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
      calc
        t⁻¹ * (D *ᵥ x) i ≤ t⁻¹ * (t * d i) :=
          mul_le_mul_of_nonneg_left hDx (inv_nonneg.mpr ht_pos.le)
        _ = d i := inv_mul_cancel_left₀ ht_pos.ne' (d i)
    obtain ⟨w, hw, hBw⟩ := (B.farkas_homogeneous c).mpr hhom
    refine hdual ⟨w, hw, ?_, ?_⟩
    · ext j
      simpa [B, c, mulVec, dotProduct, transpose_apply] using
        congrFun hBw (Sum.inl j)
    · have hr := congrFun hBw (Sum.inr ())
      simp only [B, c, mulVec, dotProduct, transpose_apply, of_apply,
        Sum.elim_inr, neg_mul, Finset.sum_neg_distrib] at hr
      have hwd : w ⬝ᵥ d = -1 := by
        have hcomm : (∑ i : m, d i * w i) = w ⬝ᵥ d :=
          Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        linarith [hr, hcomm]
      rw [hwd]
      exact neg_lt_zero.mpr zero_lt_one

/-- **Fourier–Motzkin feasibility alternative (exclusive-or form).** Over any linearly ordered
field `K`, either `D *ᵥ x ≤ d` has a primal solution `x : n → K`, or there exists a nonnegative
multiplier vector `w : m → K` with `Dᵀ *ᵥ w = 0` and `w ⬝ᵥ d < 0`, and never both. -/
theorem xor_exists_mulVec_le {m n : Type*} [Fintype m] [Fintype n]
    (D : Matrix m n K) (d : m → K) :
    Xor (∃ x : n → K, D *ᵥ x ≤ d) (∃ w : m → K, 0 ≤ w ∧ Dᵀ *ᵥ w = 0 ∧ w ⬝ᵥ d < 0) :=
  xor_iff_iff_not.mpr (D.exists_mulVec_le_iff_not_exists_dual d)

/-- **Affine Farkas lemma (inhomogeneous linear inequality duality).** Over any linearly ordered
field `K`, if the system `A *ᵥ x ≤ b` is feasible (`∃ x, A *ᵥ x ≤ b`), then an affine inequality
`c ⬝ᵥ x ≤ δ` is valid on `{x | A *ᵥ x ≤ b}` if and only if it is dominated by a nonnegative linear
combination of the constraints `A *ᵥ x ≤ b`. -/
theorem farkas_affine {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n K} {b : m → K} (hne : ∃ x : n → K, A *ᵥ x ≤ b) (c : n → K) (δ : K) :
    (∀ x : n → K, A *ᵥ x ≤ b → c ⬝ᵥ x ≤ δ) ↔
      ∃ u : m → K, 0 ≤ u ∧ Aᵀ *ᵥ u = c ∧ u ⬝ᵥ b ≤ δ := by
  constructor
  · intro h
    let B : Matrix (m ⊕ Unit) (n ⊕ Unit) K :=
      Matrix.of fun i j ↦
        match i, j with
        | Sum.inl i, Sum.inl j => A i j
        | Sum.inl i, Sum.inr () => -b i
        | Sum.inr (), Sum.inl _ => 0
        | Sum.inr (), Sum.inr () => -1
    let d : n ⊕ Unit → K := Sum.elim c (fun _ ↦ -δ)
    have hhom : ∀ z : n ⊕ Unit → K, B *ᵥ z ≤ 0 → d ⬝ᵥ z ≤ 0 := by
      intro z hz
      let x : n → K := fun j ↦ z (Sum.inl j)
      let t : K := z (Sum.inr ())
      have ht_nonneg : 0 ≤ t := by
        have hunit : (B *ᵥ z) (Sum.inr ()) ≤ 0 := hz (Sum.inr ())
        simp only [B, mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, of_apply,
          zero_mul, Finset.sum_const_zero, zero_add] at hunit
        exact neg_nonpos.mp (by simpa [t] using hunit)
      have hAx_le : ∀ i : m, (A *ᵥ x) i ≤ t * b i := fun i ↦ by
        have hi : (B *ᵥ z) (Sum.inl i) ≤ 0 := hz (Sum.inl i)
        simp only [B, mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, of_apply,
          neg_mul] at hi
        have hi' : (A *ᵥ x) i - t * b i ≤ 0 := by
          simpa [x, t, mulVec, dotProduct, sub_eq_add_neg, mul_comm] using hi
        exact sub_nonpos.mp hi'
      have hdz : d ⬝ᵥ z = c ⬝ᵥ x - δ * t := by
        simp [d, x, t, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]
      rw [hdz]
      rcases ht_nonneg.eq_or_lt with ht0 | ht_pos
      · obtain ⟨x₀, hx₀⟩ := hne
        have hAx0 : A *ᵥ x ≤ 0 := fun i ↦ by simpa [← ht0] using hAx_le i
        have hcx_nonpos : c ⬝ᵥ x ≤ 0 := by
          by_contra hcx_pos
          push Not at hcx_pos
          let s : K := (max 0 (δ - c ⬝ᵥ x₀) + 1) / (c ⬝ᵥ x)
          have hs_nonneg : 0 ≤ s :=
            div_nonneg (add_nonneg (le_max_left 0 _) zero_le_one) hcx_pos.le
          have hfeas : A *ᵥ (x₀ + s • x) ≤ b := fun i ↦ by
            have hx₀i : (A *ᵥ x₀) i ≤ b i := hx₀ i
            have hAxi : (A *ᵥ x) i ≤ 0 := hAx0 i
            rw [mulVec_add, mulVec_smul]
            change (A *ᵥ x₀) i + s * (A *ᵥ x) i ≤ b i
            exact add_le_of_le_of_nonpos hx₀i (mul_nonpos_of_nonneg_of_nonpos hs_nonneg hAxi)
          have hval : c ⬝ᵥ (x₀ + s • x) ≤ δ := h (x₀ + s • x) hfeas
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hval
          have hs_mul : s * (c ⬝ᵥ x) = max 0 (δ - c ⬝ᵥ x₀) + 1 :=
            div_mul_cancel₀ _ hcx_pos.ne'
          rw [hs_mul] at hval
          have hgt : δ < c ⬝ᵥ x₀ + (max 0 (δ - c ⬝ᵥ x₀) + 1) := by
            have hle : δ - c ⬝ᵥ x₀ ≤ max 0 (δ - c ⬝ᵥ x₀) := le_max_right 0 _
            linarith
          exact not_lt_of_ge hval hgt
        simpa [← ht0] using hcx_nonpos
      · have hy_feas : A *ᵥ (t⁻¹ • x) ≤ b := fun i ↦ by
          rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
          calc
            t⁻¹ * (A *ᵥ x) i ≤ t⁻¹ * (t * b i) :=
              mul_le_mul_of_nonneg_left (hAx_le i) (inv_nonneg.mpr ht_pos.le)
            _ = b i := inv_mul_cancel_left₀ ht_pos.ne' (b i)
        have hcy : c ⬝ᵥ (t⁻¹ • x) ≤ δ := h (t⁻¹ • x) hy_feas
        rw [dotProduct_smul, smul_eq_mul] at hcy
        have hcx : c ⬝ᵥ x ≤ δ * t := by
          have := mul_le_mul_of_nonneg_left hcy ht_pos.le
          rwa [mul_inv_cancel_left₀ ht_pos.ne', mul_comm] at this
        exact sub_nonpos.mpr hcx
    obtain ⟨w, hw, hBw⟩ := (B.farkas_homogeneous d).mpr hhom
    refine ⟨fun i ↦ w (Sum.inl i), fun i ↦ hw (Sum.inl i), ?_, ?_⟩
    · ext j
      have hj := congrFun hBw (Sum.inl j)
      simpa [B, d, mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type] using hj
    · have hr := congrFun hBw (Sum.inr ())
      simp only [B, d, mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type,
        Fintype.sum_unique, of_apply, Sum.elim_inr, neg_mul, one_mul,
        Finset.sum_neg_distrib] at hr
      have hr' : -(∑ i : m, b i * w (Sum.inl i)) + -w (Sum.inr ()) = -δ := hr
      have hub : (fun i ↦ w (Sum.inl i)) ⬝ᵥ b + w (Sum.inr ()) = δ := by
        have hcomm : (∑ i : m, b i * w (Sum.inl i)) = (fun i ↦ w (Sum.inl i)) ⬝ᵥ b :=
          Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        linarith [hr', hcomm]
      have hw_inr : 0 ≤ w (Sum.inr ()) := hw (Sum.inr ())
      linarith [hw_inr, hub]
  · rintro ⟨u, hu, rfl, hub⟩ x hx
    have hpair : (Aᵀ *ᵥ u) ⬝ᵥ x = u ⬝ᵥ (A *ᵥ x) := by
      simp only [mulVec, dotProduct, transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpair]
    refine le_trans ?_ hub
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx i) (hu i)

end Farkas

end Matrix

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Positive witness on `Fin 2 → ℝ`: the origin is an integer point. -/
theorem zero_mem_intPoints_fin_two :
    (0 : Fin 2 → ℝ) ∈ intPoints (Fin 2) :=
  zero_mem_intPoints

/-- Negative witness on `Fin 2 → ℝ`: the half-integer point `(1/2, 1/2)` is not an integer point. -/
theorem half_notMem_intPoints_fin_two :
    (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∉ intPoints (Fin 2) := by
  intro h
  obtain ⟨z, hz⟩ := mem_intPoints_iff.mp h 0
  have htwo : ((2 * z : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hz_eq : 2 * z = 1 := Int.cast_injective htwo
  omega

/-- Positive witness on `Fin 2 → ℝ`: the unit square `Set.Icc 0 1` is a rational polyhedron. -/
theorem isRationalPolyhedron_Icc_zero_one_fin_two :
    TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft (Fin 2))
      (Set.Icc (0 : Fin 2 → ℝ) 1) := by
  have h0 : (fun _ : Fin 2 ↦ ((0 : ℤ) : ℝ)) = 0 := by ext; simp
  have h1 : (fun _ : Fin 2 ↦ ((1 : ℤ) : ℝ)) = 1 := by ext; simp
  rw [← h0, ← h1]
  exact isRationalPolyhedron_pi_Icc_int 0 1

/-- Negative witness on `Fin 2 → ℝ`: the open unit square `(0, 1)²` is not a rational polyhedron
because rational polyhedra are closed. -/
theorem not_isRationalPolyhedron_pi_Ioo_zero_one_fin_two :
    ¬ TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft (Fin 2))
      (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1) :=
  not_isRationalPolyhedron_pi_Ioo_zero_one

/-- Nontrivial positive and negative separation witness for `intPoints`. -/
theorem exists_nontrivial_intPoints_separation :
    ∃ (n : Type) (_ : Fintype n) (x y : n → ℝ),
      Nontrivial (n → ℝ) ∧ x ∈ intPoints n ∧ y ∉ intPoints n :=
  ⟨Fin 2, inferInstance, 0, fun _ ↦ 1 / 2, inferInstance,
    zero_mem_intPoints_fin_two, half_notMem_intPoints_fin_two⟩

/-- Nontrivial positive and negative separation witness for `TauCeti.IsRationalPolyhedron`. -/
theorem exists_nontrivial_isRationalPolyhedron_separation :
    ∃ (n : Type) (_ : Fintype n) (P Q : Set (n → ℝ)),
      Nontrivial (n → ℝ) ∧
        TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) P ∧
        ¬ TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) Q :=
  ⟨Fin 2, inferInstance, Set.Icc 0 1, Set.pi Set.univ fun _ ↦ Set.Ioo 0 1, inferInstance,
    isRationalPolyhedron_Icc_zero_one_fin_two, not_isRationalPolyhedron_pi_Ioo_zero_one_fin_two⟩

end Witnesses
