module

public import PaperLib.LinearAlgebra.Grassmannian.Basic
public import PaperLib.LinearAlgebra.Grassmannian.PluckerEquivariance
public import TauCeti.Topology.Grassmannian.Graph

/-!
# Plücker Affine Charts, Normalized Orbit Representatives, and Row-Span Parametrizations

This module develops normalized Plücker chart representatives `Matrix.IsPluckerNormalized`,
block affine chart lifts `Matrix.pluckerChartLift` and complementary coordinate projections
`Matrix.pluckerChartCoords` on decomposed column sets `κ ⊕ τ`, the normalization operator
`Matrix.pluckerNormalize` and uniqueness of normalized representatives in each left
`Matrix.GeneralLinearGroup` orbit on `Matrix.InPluckerChart`, the linear equivalence
`Matrix.affineSpaceLinearEquiv` identifying `k × (n - k)` chart matrices with `R^(k(n - k))` of
rank `grassmannianDim k n`, the row-span chart map `Matrix.pluckerChartRowSpan` into
`Grassmannian K k (ν → K)` together with its bridge to Layer 2's coordinate graph
`TauCeti.finiteGrassmannian.graph`, and concrete `2 × 4` integer witnesses.

## Main declarations

- `Matrix.IsPluckerNormalized`, `Matrix.pluckerChartLift`, `Matrix.pluckerChartCoords`,
  `Matrix.pluckerChartEquiv`: `I`-normalized matrices with `I`-th Plücker submatrix equal to `1`,
  block chart lifts `[1 | W]`, complementary coordinate projections, and their equivalence with
  unconstrained `κ × τ` matrices.
- `Matrix.pluckerNormalize`, `Matrix.existsUnique_isPluckerNormalized_in_glOrbit`: normalization
  `(A.pluckerSubmatrix I)⁻¹ * A` on `Matrix.InPluckerChart I`, left `GL_κ(R)` invariance, and
  existence and uniqueness of an `I`-normalized representative in every left `GL_κ(R)`-orbit.
- `Matrix.affineSpaceLinearEquiv`, `Matrix.finrank_fin_sub_eq_grassmannianDim`: canonical `R`-linear
  isomorphism `Matrix (Fin k) (Fin (n - k)) R ≃ₗ[R] (Fin (grassmannianDim k n) → R)` and rank
  formula `grassmannianDim k n`.
- `Matrix.eq_of_isPluckerNormalized_of_rowSpan_le`, `Matrix.InPluckerChart.toGrassmannian`,
  `Matrix.pluckerChartRowSpan`, `Matrix.pluckerChartRowSpan_injective_on_isPluckerNormalized`,
  `Matrix.pluckerChartRowSpan_pluckerChartLift_eq_graph`,
  `Matrix.InPluckerChart.toGrassmannian_eq_graph`: row-span rigidity of normalized matrices, the
  Grassmannian row-span chart map, `GL_k(K)` invariance, injectivity on normalized representatives,
  and compatibility with `TauCeti.finiteGrassmannian.graph`.
- `pluckerWitnessMatrix24`, `exists_isPluckerNormalized_int`, `exists_not_isPluckerNormalized_int`:
  concrete `2 × 4` integer witnesses for chart membership and normalization.
-/

@[expose] public section

namespace Matrix

/-! ### Normalized Plücker representatives and block chart coordinates -/

section StandardAffineChartStructures

variable {κ τ ν R : Type*}

/-- A `κ × ν` matrix `B` is `I`-normalized if its `I`-th Plücker submatrix
`B.pluckerSubmatrix I` equals the `κ × κ` identity matrix `1`. -/
def IsPluckerNormalized [DecidableEq κ] [Zero R] [One R]
    (I : κ → ν) (B : Matrix κ ν R) : Prop :=
  B.pluckerSubmatrix I = 1

/-- Unfolding characterization of `Matrix.IsPluckerNormalized`: a matrix `B` is `I`-normalized if
and only if `B.pluckerSubmatrix I = 1`. -/
@[simp, grind =]
theorem isPluckerNormalized_iff [DecidableEq κ] [Zero R] [One R]
    (I : κ → ν) (B : Matrix κ ν R) :
    B.IsPluckerNormalized I ↔ B.pluckerSubmatrix I = 1 :=
  Iff.rfl

/-- If `B : Matrix κ ν R` satisfies `Matrix.IsPluckerNormalized I` over a type `R` with `0`, `1`,
and `1 ≠ 0`, then the column index map `I : κ → ν` is injective. -/
theorem IsPluckerNormalized.injective_of_nontrivial [DecidableEq κ] [Zero R] [One R]
    [NeZero (1 : R)] {I : κ → ν} {B : Matrix κ ν R} (hB : B.IsPluckerNormalized I) :
    Function.Injective I := by
  rw [isPluckerNormalized_iff] at hB
  intro i j hij
  by_contra hne
  have heq : (1 : Matrix κ κ R) i i = (1 : Matrix κ κ R) i j := by
    rw [← hB, pluckerSubmatrix_apply, pluckerSubmatrix_apply, hij]
  rw [one_apply_eq, one_apply_ne hne] at heq
  exact one_ne_zero heq

/-- For a decomposed column index set `κ ⊕ τ`, the affine chart lift `[1 | W]` embeds an
unconstrained `κ × τ` matrix `W` into `Matrix κ (κ ⊕ τ) R` by placing the identity matrix on the
`Sum.inl` columns and `W` on the `Sum.inr` columns. -/
def pluckerChartLift [DecidableEq κ] [Zero R] [One R]
    (W : Matrix κ τ R) : Matrix κ (κ ⊕ τ) R :=
  Matrix.of fun r ↦ Sum.elim ((1 : Matrix κ κ R) r) (W r)

/-- Definitional equation for `Matrix.pluckerChartLift`. -/
theorem pluckerChartLift_def [DecidableEq κ] [Zero R] [One R]
    (W : Matrix κ τ R) :
    pluckerChartLift W = Matrix.of fun r ↦ Sum.elim ((1 : Matrix κ κ R) r) (W r) :=
  rfl

/-- Evaluating `Matrix.pluckerChartLift` on a left column `Sum.inl c` returns `(1 : Matrix κ κ R)`
at `(r, c)`. -/
@[simp, grind =]
theorem pluckerChartLift_apply_inl [DecidableEq κ] [Zero R] [One R]
    (W : Matrix κ τ R) (r c : κ) :
    pluckerChartLift W r (Sum.inl c) = (1 : Matrix κ κ R) r c :=
  rfl

/-- Evaluating `Matrix.pluckerChartLift` on a right column `Sum.inr c` returns `W r c`. -/
@[simp, grind =]
theorem pluckerChartLift_apply_inr [DecidableEq κ] [Zero R] [One R]
    (W : Matrix κ τ R) (r : κ) (c : τ) :
    pluckerChartLift W r (Sum.inr c) = W r c :=
  rfl

/-- The affine chart coordinate projection extracting the complementary `κ × τ` submatrix along
`Sum.inr` from `B : Matrix κ (κ ⊕ τ) R`. -/
def pluckerChartCoords (B : Matrix κ (κ ⊕ τ) R) : Matrix κ τ R :=
  B.submatrix id Sum.inr

/-- Definitional equation for `Matrix.pluckerChartCoords`. -/
theorem pluckerChartCoords_def (B : Matrix κ (κ ⊕ τ) R) :
    B.pluckerChartCoords = B.submatrix id Sum.inr :=
  rfl

/-- Entrywise evaluation of `Matrix.pluckerChartCoords`: the `(r, c)`-entry is `B r (Sum.inr c)`. -/
@[simp, grind =]
theorem pluckerChartCoords_apply (B : Matrix κ (κ ⊕ τ) R) (r : κ) (c : τ) :
    B.pluckerChartCoords r c = B r (Sum.inr c) :=
  rfl

/-- Extracting the initial `Sum.inl` submatrix via `Matrix.pluckerSubmatrix` from
`Matrix.pluckerChartLift W` yields the `κ × κ` identity matrix. -/
@[simp]
theorem pluckerSubmatrix_pluckerChartLift [DecidableEq κ] [Zero R] [One R]
    (W : Matrix κ τ R) :
    (pluckerChartLift W).pluckerSubmatrix Sum.inl = 1 := by
  ext r c
  rw [pluckerSubmatrix_apply, pluckerChartLift_apply_inl]

/-- Every affine chart lift `Matrix.pluckerChartLift W` satisfies `Matrix.IsPluckerNormalized` along
`Sum.inl`. -/
theorem isPluckerNormalized_pluckerChartLift [DecidableEq κ] [Zero R] [One R]
    (W : Matrix κ τ R) :
    (pluckerChartLift W).IsPluckerNormalized Sum.inl :=
  pluckerSubmatrix_pluckerChartLift W

/-- Projecting `Matrix.pluckerChartLift W` onto its complementary `Sum.inr` coordinates via
`Matrix.pluckerChartCoords` recovers `W`. -/
@[simp]
theorem pluckerChartCoords_pluckerChartLift [DecidableEq κ] [Zero R] [One R]
    (W : Matrix κ τ R) :
    (pluckerChartLift W).pluckerChartCoords = W := by
  ext r c
  rfl

/-- Any matrix `B : Matrix κ (κ ⊕ τ) R` satisfying `Matrix.IsPluckerNormalized Sum.inl` is
recovered by applying `Matrix.pluckerChartLift` to `B.pluckerChartCoords`. -/
theorem pluckerChartLift_pluckerChartCoords [DecidableEq κ] [Zero R] [One R]
    {B : Matrix κ (κ ⊕ τ) R} (hB : B.IsPluckerNormalized Sum.inl) :
    pluckerChartLift B.pluckerChartCoords = B := by
  rw [isPluckerNormalized_iff] at hB
  ext r (c | c)
  · rw [pluckerChartLift_apply_inl, ← hB, pluckerSubmatrix_apply]
  · rfl

/-- Canonical equivalence between matrices in `Matrix κ (κ ⊕ τ) R` satisfying
`Matrix.IsPluckerNormalized Sum.inl` and the unconstrained coordinate space `Matrix κ τ R`, given by
`Matrix.pluckerChartCoords` and `Matrix.pluckerChartLift`. -/
def pluckerChartEquiv [DecidableEq κ] [Zero R] [One R] :
    {B : Matrix κ (κ ⊕ τ) R // B.IsPluckerNormalized Sum.inl} ≃ Matrix κ τ R where
  toFun B := B.val.pluckerChartCoords
  invFun W := ⟨pluckerChartLift W, isPluckerNormalized_pluckerChartLift W⟩
  left_inv B := Subtype.ext (pluckerChartLift_pluckerChartCoords B.property)
  right_inv W := pluckerChartCoords_pluckerChartLift W

/-- Definitional equation for `Matrix.pluckerChartEquiv`. -/
theorem pluckerChartEquiv_def [DecidableEq κ] [Zero R] [One R] :
    pluckerChartEquiv (κ := κ) (τ := τ) (R := R) =
      { toFun := fun B ↦ B.val.pluckerChartCoords
        invFun := fun W ↦ ⟨pluckerChartLift W, isPluckerNormalized_pluckerChartLift W⟩
        left_inv := fun B ↦ Subtype.ext (pluckerChartLift_pluckerChartCoords B.property)
        right_inv := fun W ↦ pluckerChartCoords_pluckerChartLift W } :=
  rfl

/-- Forward evaluation of `Matrix.pluckerChartEquiv` extracts `Matrix.pluckerChartCoords`. -/
@[simp, grind =]
theorem pluckerChartEquiv_apply [DecidableEq κ] [Zero R] [One R]
    (B : {B : Matrix κ (κ ⊕ τ) R // B.IsPluckerNormalized Sum.inl}) :
    pluckerChartEquiv B = B.val.pluckerChartCoords :=
  rfl

/-- Inverse evaluation of `Matrix.pluckerChartEquiv` constructs `Matrix.pluckerChartLift`. -/
@[simp, grind =]
theorem pluckerChartEquiv_symm_apply [DecidableEq κ] [Zero R] [One R]
    (W : Matrix κ τ R) :
    ((pluckerChartEquiv.symm W : {B : Matrix κ (κ ⊕ τ) R // B.IsPluckerNormalized Sum.inl}) :
      Matrix κ (κ ⊕ τ) R) = pluckerChartLift W :=
  rfl

end StandardAffineChartStructures

/-! ### Normalization on Plücker charts and unique `GL_κ(R)`-orbit representatives -/

section StandardAffineCharts

variable {κ τ ν R : Type*} [Fintype κ] [DecidableEq κ] [CommRing R]

/-- Every `I`-normalized matrix `B` (`Matrix.IsPluckerNormalized`) has `I`-th Plücker minor equal to
`1`. -/
theorem IsPluckerNormalized.pluckerMinor_eq_one {I : κ → ν} {B : Matrix κ ν R}
    (hB : B.IsPluckerNormalized I) :
    B.pluckerMinor I = 1 := by
  rw [isPluckerNormalized_iff] at hB
  rw [pluckerMinor_def, hB, det_one]

/-- Every `I`-normalized matrix `B` (`Matrix.IsPluckerNormalized`) belongs to
`Matrix.InPluckerChart I`. -/
theorem IsPluckerNormalized.inPluckerChart {I : κ → ν} {B : Matrix κ ν R}
    (hB : B.IsPluckerNormalized I) :
    B.InPluckerChart I := by
  rw [inPluckerChart_iff, hB.pluckerMinor_eq_one]
  exact isUnit_one

/-- Every affine chart lift `Matrix.pluckerChartLift W` has `Sum.inl` Plücker minor equal to `1`. -/
@[simp]
theorem pluckerMinor_pluckerChartLift (W : Matrix κ τ R) :
    (pluckerChartLift W).pluckerMinor Sum.inl = 1 :=
  (isPluckerNormalized_pluckerChartLift W).pluckerMinor_eq_one

/-- Every affine chart lift `Matrix.pluckerChartLift W` belongs to `Matrix.InPluckerChart` along
`Sum.inl`. -/
theorem inPluckerChart_pluckerChartLift (W : Matrix κ τ R) :
    (pluckerChartLift W).InPluckerChart Sum.inl :=
  (isPluckerNormalized_pluckerChartLift W).inPluckerChart

/-- The `I`-normalized representative `(A.pluckerSubmatrix I)⁻¹ * A` of a `κ × ν` matrix `A` on the
`I`-th Plücker chart, obtained by left-multiplying `A` by the nonsingular inverse of
`A.pluckerSubmatrix I`. -/
noncomputable def pluckerNormalize (I : κ → ν) (A : Matrix κ ν R) : Matrix κ ν R :=
  (A.pluckerSubmatrix I)⁻¹ * A

/-- Definitional unfolding of `Matrix.pluckerNormalize` as `(A.pluckerSubmatrix I)⁻¹ * A`. -/
theorem pluckerNormalize_def (I : κ → ν) (A : Matrix κ ν R) :
    A.pluckerNormalize I = (A.pluckerSubmatrix I)⁻¹ * A :=
  rfl

/-- Normalizing the zero matrix via `Matrix.pluckerNormalize` yields zero. -/
@[simp]
theorem pluckerNormalize_zero (I : κ → ν) :
    (0 : Matrix κ ν R).pluckerNormalize I = 0 :=
  Matrix.mul_zero _

/-- For any matrix `A` in `Matrix.InPluckerChart I`, the `I`-th Plücker submatrix of
`A.pluckerNormalize I` is the identity matrix `1`. -/
theorem pluckerSubmatrix_pluckerNormalize {I : κ → ν} {A : Matrix κ ν R}
    (hA : A.InPluckerChart I) :
    (A.pluckerNormalize I).pluckerSubmatrix I = 1 := by
  rw [pluckerNormalize_def, pluckerSubmatrix_mul, nonsing_inv_mul _ hA.isUnit_det]

/-- For any matrix `A` in `Matrix.InPluckerChart I`, its normalized representative
`A.pluckerNormalize I` satisfies `Matrix.IsPluckerNormalized I`. -/
theorem isPluckerNormalized_pluckerNormalize {I : κ → ν} {A : Matrix κ ν R}
    (hA : A.InPluckerChart I) :
    (A.pluckerNormalize I).IsPluckerNormalized I :=
  pluckerSubmatrix_pluckerNormalize hA

/-- For any matrix `A` in `Matrix.InPluckerChart I`, the `I`-th Plücker minor of
`A.pluckerNormalize I` equals `1`. -/
theorem pluckerMinor_pluckerNormalize {I : κ → ν} {A : Matrix κ ν R}
    (hA : A.InPluckerChart I) :
    (A.pluckerNormalize I).pluckerMinor I = 1 :=
  (isPluckerNormalized_pluckerNormalize hA).pluckerMinor_eq_one

/-- For any matrix `A` in `Matrix.InPluckerChart I`, `A.pluckerNormalize I` also belongs to
`Matrix.InPluckerChart I`. -/
theorem inPluckerChart_pluckerNormalize {I : κ → ν} {A : Matrix κ ν R}
    (hA : A.InPluckerChart I) :
    (A.pluckerNormalize I).InPluckerChart I :=
  (isPluckerNormalized_pluckerNormalize hA).inPluckerChart

/-- Reconstruction of a matrix `A` in `Matrix.InPluckerChart I` from `A.pluckerSubmatrix I` and
`A.pluckerNormalize I`: `A.pluckerSubmatrix I * A.pluckerNormalize I = A`. -/
theorem pluckerSubmatrix_mul_pluckerNormalize {I : κ → ν} {A : Matrix κ ν R}
    (hA : A.InPluckerChart I) :
    A.pluckerSubmatrix I * A.pluckerNormalize I = A := by
  rw [pluckerNormalize_def, ← Matrix.mul_assoc, mul_nonsing_inv _ hA.isUnit_det, Matrix.one_mul]

/-- If `B : Matrix κ ν R` satisfies `Matrix.IsPluckerNormalized I`, then `Matrix.pluckerNormalize I`
leaves `B` fixed. -/
theorem IsPluckerNormalized.pluckerNormalize_eq_self {I : κ → ν} {B : Matrix κ ν R}
    (hB : B.IsPluckerNormalized I) :
    B.pluckerNormalize I = B := by
  rw [isPluckerNormalized_iff] at hB
  rw [pluckerNormalize_def, hB, inv_one, Matrix.one_mul]

/-- Normalizing an affine chart lift `Matrix.pluckerChartLift W` along `Sum.inl` leaves it fixed. -/
@[simp]
theorem pluckerNormalize_pluckerChartLift (W : Matrix κ τ R) :
    (pluckerChartLift W).pluckerNormalize Sum.inl = pluckerChartLift W :=
  (isPluckerNormalized_pluckerChartLift W).pluckerNormalize_eq_self

/-- Idempotence of `Matrix.pluckerNormalize` on `Matrix.InPluckerChart I`. -/
theorem pluckerNormalize_idem {I : κ → ν} {A : Matrix κ ν R}
    (hA : A.InPluckerChart I) :
    (A.pluckerNormalize I).pluckerNormalize I = A.pluckerNormalize I :=
  (isPluckerNormalized_pluckerNormalize hA).pluckerNormalize_eq_self

/-- Invariance of `Matrix.pluckerNormalize` under left row operations by any matrix
`g : Matrix κ κ R` with invertible determinant:
`(g * A).pluckerNormalize I = A.pluckerNormalize I`. -/
theorem pluckerNormalize_mul (g : Matrix κ κ R) (hg : IsUnit g.det)
    (I : κ → ν) (A : Matrix κ ν R) :
    (g * A).pluckerNormalize I = A.pluckerNormalize I := by
  rw [pluckerNormalize_def, pluckerSubmatrix_mul, mul_inv_rev, Matrix.mul_assoc,
    ← Matrix.mul_assoc g⁻¹, nonsing_inv_mul g hg, Matrix.one_mul, pluckerNormalize_def]

/-- If `B = g * A` satisfies `Matrix.IsPluckerNormalized I` for some `g : Matrix κ κ R` and `A` in
`Matrix.InPluckerChart I`, then `g = (A.pluckerSubmatrix I)⁻¹`. -/
theorem eq_inv_pluckerSubmatrix_of_isPluckerNormalized_mul
    {g : Matrix κ κ R} {I : κ → ν} {A B : Matrix κ ν R}
    (hA : A.InPluckerChart I) (hB : B.IsPluckerNormalized I) (hBA : B = g * A) :
    g = (A.pluckerSubmatrix I)⁻¹ := by
  rw [isPluckerNormalized_iff] at hB
  have hsub : g * A.pluckerSubmatrix I = 1 := by
    rw [← pluckerSubmatrix_mul, ← hBA, hB]
  rw [← Matrix.mul_one g, ← mul_nonsing_inv _ hA.isUnit_det, ← Matrix.mul_assoc, hsub,
    Matrix.one_mul]

/-- Uniqueness of the `I`-normalized representative: if `B = g * A` satisfies
`Matrix.IsPluckerNormalized I` for some `g : Matrix κ κ R` and `A` in `Matrix.InPluckerChart I`,
then `B = A.pluckerNormalize I`. -/
theorem eq_pluckerNormalize_of_isPluckerNormalized_mul
    {g : Matrix κ κ R} {I : κ → ν} {A B : Matrix κ ν R}
    (hA : A.InPluckerChart I) (hB : B.IsPluckerNormalized I) (hBA : B = g * A) :
    B = A.pluckerNormalize I := by
  rw [hBA, eq_inv_pluckerSubmatrix_of_isPluckerNormalized_mul hA hB hBA, pluckerNormalize_def]

/-- For every matrix `A` in `Matrix.InPluckerChart I`, `A.pluckerNormalize I` is the unique matrix
satisfying `Matrix.IsPluckerNormalized I` in the left `Matrix.GeneralLinearGroup κ R`-orbit of
`A`. -/
theorem existsUnique_isPluckerNormalized_in_glOrbit {I : κ → ν} {A : Matrix κ ν R}
    (hA : A.InPluckerChart I) :
    ∃! B : Matrix κ ν R,
      B.IsPluckerNormalized I ∧
        ∃ g : Matrix.GeneralLinearGroup κ R, B = (g : Matrix κ κ R) * A := by
  refine ⟨A.pluckerNormalize I, ⟨isPluckerNormalized_pluckerNormalize hA, ?_⟩, ?_⟩
  · refine ⟨(Matrix.nonsingInvUnit (A.pluckerSubmatrix I) hA.isUnit_det)⁻¹, ?_⟩
    rw [Matrix.coe_units_inv]
    rfl
  · rintro B ⟨hB, g, hBA⟩
    exact eq_pluckerNormalize_of_isPluckerNormalized_mul hA hB hBA

end StandardAffineCharts

/-! ### Free affine coordinate space equivalence and chart rank -/

section AffineChartDimension

variable (R : Type*) [Semiring R] (k n : ℕ) in
/-- For any semiring `R`, canonical `R`-linear isomorphism
`Matrix (Fin k) (Fin (n - k)) R ≃ₗ[R] (Fin (grassmannianDim k n) → R)` identifying the complementary
matrix coordinates of a standard Grassmannian chart with the free coordinate module of rank
`grassmannianDim k n`. -/
def affineSpaceLinearEquiv :
    Matrix (Fin k) (Fin (n - k)) R ≃ₗ[R] (Fin (grassmannianDim k n) → R) where
  toFun W i := W (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  invFun v r c := v (finProdFinEquiv (r, c))
  left_inv W := by
    ext r c
    simp
  right_inv v := by
    ext i
    exact congrArg v (finProdFinEquiv.apply_symm_apply i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional equation for `Matrix.affineSpaceLinearEquiv`. -/
theorem affineSpaceLinearEquiv_def (R : Type*) [Semiring R] (k n : ℕ) :
    affineSpaceLinearEquiv R k n =
      { toFun := fun W i ↦ W (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
        invFun := fun v r c ↦ v (finProdFinEquiv (r, c))
        left_inv := fun W ↦ by ext r c; simp
        right_inv := fun v ↦ by ext i; exact congrArg v (finProdFinEquiv.apply_symm_apply i)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } :=
  rfl

/-- Forward evaluation of `Matrix.affineSpaceLinearEquiv` via `finProdFinEquiv`. -/
@[simp, grind =]
theorem affineSpaceLinearEquiv_apply {R : Type*} [Semiring R] {k n : ℕ}
    (W : Matrix (Fin k) (Fin (n - k)) R) (i : Fin (grassmannianDim k n)) :
    affineSpaceLinearEquiv R k n W i =
      W (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 :=
  rfl

/-- Inverse evaluation of `Matrix.affineSpaceLinearEquiv` via `finProdFinEquiv`. -/
@[simp, grind =]
theorem affineSpaceLinearEquiv_symm_apply {R : Type*} [Semiring R] {k n : ℕ}
    (v : Fin (grassmannianDim k n) → R) (r : Fin k) (c : Fin (n - k)) :
    (affineSpaceLinearEquiv R k n).symm v r c = v (finProdFinEquiv (r, c)) :=
  rfl

/-- Over any semiring `R` satisfying `StrongRankCondition`, the free `R`-module
`Matrix (Fin k) (Fin (n - k)) R` of complementary Grassmannian chart coordinates has
`Module.finrank` equal to `grassmannianDim k n = k * (n - k)`. -/
theorem finrank_fin_sub_eq_grassmannianDim (R : Type*) [Semiring R] [StrongRankCondition R]
    (k n : ℕ) :
    Module.finrank R (Matrix (Fin k) (Fin (n - k)) R) = grassmannianDim k n := by
  rw [Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one,
    grassmannianDim_def]

end AffineChartDimension

/-! ### Row-span chart map into `Grassmannian` and bridge to `TauCeti` coordinate graphs -/

section GrassmannianRowSpanChart

/-- Over a semiring `R`, if two `I`-normalized matrices `B₁, B₂ : Matrix κ ν R`
(`Matrix.IsPluckerNormalized`) satisfy an inclusion of row spans, then `B₁ = B₂`. -/
theorem eq_of_isPluckerNormalized_of_rowSpan_le {κ ν R : Type*} [Finite κ] [DecidableEq κ]
    [Semiring R] {I : κ → ν} {B₁ B₂ : Matrix κ ν R}
    (hB₁ : B₁.IsPluckerNormalized I) (hB₂ : B₂.IsPluckerNormalized I)
    (hspan : Submodule.span R (Set.range B₁.row) ≤ Submodule.span R (Set.range B₂.row)) :
    B₁ = B₂ := by
  cases nonempty_fintype κ
  rw [isPluckerNormalized_iff] at hB₁ hB₂
  ext r j
  have hmem : B₁.row r ∈ Submodule.span R (Set.range B₂.row) :=
    hspan (Submodule.subset_span ⟨r, rfl⟩)
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  rcases hmem with ⟨c, hc⟩
  have hc_eq : ∀ s : κ, c s = if r = s then 1 else 0 := fun s ↦ by
    have hs := congrFun hc (I s)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, row_apply] at hs
    have h2 : ∀ t : κ, B₂ t (I s) = if t = s then 1 else 0 := fun t ↦ by
      rw [← pluckerSubmatrix_apply B₂ I t s, hB₂, Matrix.one_apply]
    have h1 : B₁ r (I s) = if r = s then 1 else 0 := by
      rw [← pluckerSubmatrix_apply B₁ I r s, hB₁, Matrix.one_apply]
    simp only [h2, h1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hs
    exact hs
  have hj := congrFun hc j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, row_apply, hc_eq, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hj
  exact hj.symm

/-- Over a field `K`, for any matrix `A : Matrix (Fin k) ν K` in `Matrix.InPluckerChart I`, the span
of its rows is a `k`-dimensional Grassmannian subspace (`Submodule.IsGrassmannianSubspace`) of
`ν → K`. -/
theorem InPluckerChart.isGrassmannianSubspace_rowSpan {k : ℕ} {ν K : Type*} [Field K]
    {I : Fin k → ν} {A : Matrix (Fin k) ν K} (hA : A.InPluckerChart I) :
    (Submodule.span K (Set.range A.row)).IsGrassmannianSubspace k := by
  rw [Submodule.isGrassmannianSubspace_iff]
  refine ⟨Module.Finite.span_of_finite K (Set.finite_range A.row), ?_⟩
  rw [finrank_span_eq_card hA.linearIndependent_rows, Fintype.card_fin]

/-- The `k`-plane point in `Grassmannian K k (ν → K)` spanned by the rows of a matrix
`A : Matrix (Fin k) ν K` in `Matrix.InPluckerChart I` over a field `K`. -/
def InPluckerChart.toGrassmannian {k : ℕ} {ν K : Type*} [Field K]
    {I : Fin k → ν} {A : Matrix (Fin k) ν K} (hA : A.InPluckerChart I) :
    Grassmannian K k (ν → K) :=
  ⟨Submodule.span K (Set.range A.row), hA.isGrassmannianSubspace_rowSpan⟩

/-- Definitional equation for `Matrix.InPluckerChart.toGrassmannian`. -/
theorem InPluckerChart.toGrassmannian_def {k : ℕ} {ν K : Type*} [Field K]
    {I : Fin k → ν} {A : Matrix (Fin k) ν K} (hA : A.InPluckerChart I) :
    hA.toGrassmannian = ⟨Submodule.span K (Set.range A.row), hA.isGrassmannianSubspace_rowSpan⟩ :=
  rfl

/-- The underlying submodule of `Matrix.InPluckerChart.toGrassmannian` is the `Submodule.span` of
the rows of `A`. -/
@[simp, grind =]
theorem InPluckerChart.toGrassmannian_submodule {k : ℕ} {ν K : Type*} [Field K]
    {I : Fin k → ν} {A : Matrix (Fin k) ν K} (hA : A.InPluckerChart I) :
    hA.toGrassmannian.submodule = Submodule.span K (Set.range A.row) :=
  rfl

/-- The row-span chart map sending each matrix `A : Matrix (Fin k) ν K` in `Matrix.InPluckerChart I`
over a field `K` to the `k`-plane spanned by its rows in `Grassmannian K k (ν → K)`. -/
def pluckerChartRowSpan (K : Type*) [Field K] (k : ℕ) {ν : Type*} (I : Fin k → ν) :
    {A : Matrix (Fin k) ν K // A.InPluckerChart I} → Grassmannian K k (ν → K) :=
  fun A ↦ A.property.toGrassmannian

/-- Definitional equation for `Matrix.pluckerChartRowSpan`. -/
theorem pluckerChartRowSpan_def (K : Type*) [Field K] (k : ℕ) {ν : Type*} (I : Fin k → ν) :
    pluckerChartRowSpan K k I = fun A ↦ A.property.toGrassmannian :=
  rfl

/-- Evaluating `Matrix.pluckerChartRowSpan` on `A` returns `A.2.toGrassmannian`. -/
@[simp, grind =]
theorem pluckerChartRowSpan_apply {K : Type*} [Field K] {k : ℕ} {ν : Type*} (I : Fin k → ν)
    (A : {A : Matrix (Fin k) ν K // A.InPluckerChart I}) :
    pluckerChartRowSpan K k I A = A.property.toGrassmannian :=
  rfl

/-- Invariance of `Matrix.pluckerChartRowSpan` under left multiplication by any matrix
`g : Matrix (Fin k) (Fin k) K` with invertible determinant. -/
theorem pluckerChartRowSpan_mul {K : Type*} [Field K] {k : ℕ} {ν : Type*} (I : Fin k → ν)
    (g : Matrix (Fin k) (Fin k) K) (hg : IsUnit g.det)
    (A : {A : Matrix (Fin k) ν K // A.InPluckerChart I}) :
    pluckerChartRowSpan K k I ⟨g * A.val, (inPluckerChart_mul_iff g hg I A.val).mpr A.property⟩ =
      pluckerChartRowSpan K k I A :=
  Grassmannian.ext (rowSpan_mul_eq g hg A.val)

/-- Invariance of `Matrix.pluckerChartRowSpan` under the left row-operation action of
`Matrix.GeneralLinearGroup (Fin k) K`. -/
theorem pluckerChartRowSpan_generalLinearGroup_mul {K : Type*} [Field K] {k : ℕ} {ν : Type*}
    (I : Fin k → ν) (g : Matrix.GeneralLinearGroup (Fin k) K)
    (A : {A : Matrix (Fin k) ν K // A.InPluckerChart I}) :
    pluckerChartRowSpan K k I
        ⟨(g : Matrix (Fin k) (Fin k) K) * A.val,
          (inPluckerChart_mul_iff (g : Matrix (Fin k) (Fin k) K)
            (Matrix.GeneralLinearGroup.det g).isUnit I A.val).mpr A.property⟩ =
      pluckerChartRowSpan K k I A :=
  pluckerChartRowSpan_mul I (g : Matrix (Fin k) (Fin k) K)
    (Matrix.GeneralLinearGroup.det g).isUnit A

/-- Injectivity of `Matrix.pluckerChartRowSpan` restricted to `I`-normalized matrices
(`Matrix.IsPluckerNormalized`): two `I`-normalized matrices in `Matrix (Fin k) ν K` spanning the
same point of `Grassmannian K k (ν → K)` are equal. -/
theorem pluckerChartRowSpan_injective_on_isPluckerNormalized {K : Type*} [Field K] {k : ℕ}
    {ν : Type*} (I : Fin k → ν) :
    Function.Injective (fun B : {B : Matrix (Fin k) ν K // B.IsPluckerNormalized I} ↦
      pluckerChartRowSpan K k I ⟨B.val, B.property.inPluckerChart⟩) := by
  intro B₁ B₂ h
  have hspan : Submodule.span K (Set.range B₁.val.row) = Submodule.span K (Set.range B₂.val.row) :=
    congrArg Grassmannian.submodule h
  exact Subtype.ext (eq_of_isPluckerNormalized_of_rowSpan_le B₁.property B₂.property hspan.le)

/-- Reindexing `Matrix.pluckerChartLift W` along `finSumFinEquiv.symm : Fin (r + q) ≃ Fin r ⊕ Fin q`
yields a matrix normalized along `Fin.castAdd q` (`Matrix.IsPluckerNormalized`). -/
theorem isPluckerNormalized_pluckerChartLift_finSumFinEquiv
    {K : Type*} [Zero K] [One K] {r q : ℕ} (W : Matrix (Fin r) (Fin q) K) :
    ((pluckerChartLift W).submatrix id finSumFinEquiv.symm).IsPluckerNormalized
      (Fin.castAdd q) := by
  rw [isPluckerNormalized_iff]
  ext i j
  simp [pluckerSubmatrix_apply]

/-- For any `r × q` matrix `W` over a field `K`, applying `Matrix.pluckerChartRowSpan` to
`(pluckerChartLift W).submatrix id finSumFinEquiv.symm` corresponds under
`(Grassmannian.equivFiniteGrassmannian K r (r + q)).symm` to Layer 2's coordinate graph
`TauCeti.finiteGrassmannian.graph W`. -/
theorem pluckerChartRowSpan_pluckerChartLift_eq_graph
    {K : Type*} [Field K] {r q : ℕ} (W : Matrix (Fin r) (Fin q) K) :
    pluckerChartRowSpan K r (Fin.castAdd q)
        ⟨(pluckerChartLift W).submatrix id finSumFinEquiv.symm,
          (isPluckerNormalized_pluckerChartLift_finSumFinEquiv W).inPluckerChart⟩ =
      (Grassmannian.equivFiniteGrassmannian K r (r + q)).symm
        (TauCeti.finiteGrassmannian.graph W) := by
  apply Grassmannian.ext
  rw [pluckerChartRowSpan_apply, InPluckerChart.toGrassmannian_submodule,
    Grassmannian.submodule_equivFiniteGrassmannian_symm_apply,
    ← TauCeti.finiteGrassmannian.frameSpan_graphFrame,
    TauCeti.finiteGrassmannian.coe_frameSpan]
  congr 2
  ext i k
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) k
  · simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  · simp

/-- Every matrix `A : Matrix (Fin r) (Fin (r + q)) K` in the initial Plücker chart
`A.InPluckerChart (Fin.castAdd q)` over a field `K` spans the coordinate graph
`TauCeti.finiteGrassmannian.graph` of its normalized complementary block
`(A.pluckerNormalize (Fin.castAdd q)).submatrix id (Fin.natAdd r)`. -/
theorem InPluckerChart.toGrassmannian_eq_graph
    {K : Type*} [Field K] {r q : ℕ} {A : Matrix (Fin r) (Fin (r + q)) K}
    (hA : A.InPluckerChart (Fin.castAdd q)) :
    hA.toGrassmannian =
      (Grassmannian.equivFiniteGrassmannian K r (r + q)).symm
        (TauCeti.finiteGrassmannian.graph
          ((A.pluckerNormalize (Fin.castAdd q)).submatrix id (Fin.natAdd r))) := by
  apply Grassmannian.ext
  have hframe :
      TauCeti.finiteGrassmannian.frameSpan ⟨A.row, hA.linearIndependent_rows⟩ =
        TauCeti.finiteGrassmannian.graph
          ((A.pluckerNormalize (Fin.castAdd q)).submatrix id (Fin.natAdd r)) := by
    rw [TauCeti.finiteGrassmannian.frameSpan_eq_graph_iff]
    dsimp only
    have hsub1 :
        Matrix.submatrix A.row id (Fin.castAdd q) = A.pluckerSubmatrix (Fin.castAdd q) := by
      ext i j
      rfl
    have hsub2 :
        Matrix.submatrix A.row id (Fin.natAdd r) = A.submatrix id (Fin.natAdd r) := by
      ext i j
      rfl
    rw [hsub1, hsub2]
    refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr hA.isUnit_det, ?_⟩
    ext i j
    simp [pluckerNormalize_def, Matrix.mul_apply]
  rw [InPluckerChart.toGrassmannian_submodule,
    Grassmannian.submodule_equivFiniteGrassmannian_symm_apply, ← hframe,
    TauCeti.finiteGrassmannian.coe_frameSpan]

end GrassmannianRowSpanChart

end Matrix

/-! ### Concrete `2 × 4` integer witnesses -/

section PluckerChartWitnesses

/-- Concrete `2 × 4` integer matrix `[[1, 2, 3, 4], [0, 1, 5, 6]]` whose initial `2 × 2` Plücker
submatrix is unipotent upper triangular with determinant `1`. -/
def pluckerWitnessMatrix24 : Matrix (Fin 2) (Fin 4) ℤ :=
  Matrix.of fun
    | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 4
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 5 | 1, 3 => 6

/-- Definitional equation for `pluckerWitnessMatrix24`. -/
theorem pluckerWitnessMatrix24_def :
    pluckerWitnessMatrix24 = Matrix.of fun
      | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 4
      | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 5 | 1, 3 => 6 :=
  rfl

/-- The concrete integer matrix `pluckerWitnessMatrix24` belongs to the initial `2 × 2` Plücker
chart `Matrix.InPluckerChart ![0, 1]` over `ℤ`. -/
theorem inPluckerChart_pluckerWitnessMatrix24 :
    pluckerWitnessMatrix24.InPluckerChart ![0, 1] := by
  have hdet : pluckerWitnessMatrix24.pluckerMinor ![0, 1] = 1 := by
    rw [Matrix.pluckerMinor_def, Matrix.det_fin_two]
    decide
  rw [Matrix.inPluckerChart_iff, hdet]
  exact isUnit_one

/-- Although `pluckerWitnessMatrix24` belongs to `Matrix.InPluckerChart ![0, 1]`, it does not
satisfy `Matrix.IsPluckerNormalized ![0, 1]` because its `(0, 1)`-entry is `2 ≠ 0`. -/
theorem not_isPluckerNormalized_pluckerWitnessMatrix24 :
    ¬ pluckerWitnessMatrix24.IsPluckerNormalized ![0, 1] := by
  rw [Matrix.isPluckerNormalized_iff]
  intro h
  have h01 := congrFun (congrFun h 0) 1
  rw [Matrix.pluckerSubmatrix_apply] at h01
  exact absurd h01 (by decide)

/-- Applying `Matrix.pluckerNormalize ![0, 1]` to `pluckerWitnessMatrix24` produces a `2 × 4`
integer matrix satisfying `Matrix.IsPluckerNormalized ![0, 1]`. -/
theorem isPluckerNormalized_pluckerNormalize_pluckerWitnessMatrix24 :
    (pluckerWitnessMatrix24.pluckerNormalize ![0, 1]).IsPluckerNormalized ![0, 1] :=
  Matrix.isPluckerNormalized_pluckerNormalize inPluckerChart_pluckerWitnessMatrix24

/-- The zero `2 × 4` integer matrix does not belong to `Matrix.InPluckerChart ![0, 1]`. -/
theorem not_inPluckerChart_zero_int :
    ¬ (0 : Matrix (Fin 2) (Fin 4) ℤ).InPluckerChart ![0, 1] := by
  have hdet : (0 : Matrix (Fin 2) (Fin 4) ℤ).pluckerMinor ![0, 1] = 0 := by
    rw [Matrix.pluckerMinor_def, Matrix.pluckerSubmatrix_zero, Matrix.det_fin_two]
    rfl
  rw [Matrix.inPluckerChart_iff, hdet]
  exact not_isUnit_zero

/-- The zero `2 × 4` integer matrix does not satisfy `Matrix.IsPluckerNormalized ![0, 1]`. -/
theorem not_isPluckerNormalized_zero_int :
    ¬ (0 : Matrix (Fin 2) (Fin 4) ℤ).IsPluckerNormalized ![0, 1] :=
  fun h ↦ not_inPluckerChart_zero_int h.inPluckerChart

/-- Non-vacuity witness for `Matrix.IsPluckerNormalized` over `ℤ`. -/
theorem exists_isPluckerNormalized_int :
    ∃ B : Matrix (Fin 2) (Fin 4) ℤ, B.IsPluckerNormalized ![0, 1] :=
  ⟨pluckerWitnessMatrix24.pluckerNormalize ![0, 1],
    isPluckerNormalized_pluckerNormalize_pluckerWitnessMatrix24⟩

/-- Non-tautology witness for `Matrix.IsPluckerNormalized` over `ℤ`. -/
theorem exists_not_isPluckerNormalized_int :
    ∃ B : Matrix (Fin 2) (Fin 4) ℤ, ¬ B.IsPluckerNormalized ![0, 1] :=
  ⟨pluckerWitnessMatrix24, not_isPluckerNormalized_pluckerWitnessMatrix24⟩

end PluckerChartWitnesses
