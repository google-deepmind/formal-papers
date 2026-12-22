module

public import PaperLib.Algebra.Tropical.Hypersurface.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# The Four Fundamental Subspaces, Dot-Product Orthogonal Complements, and Rank Theory

This module develops the linear-algebraic and Euclidean theory of the four fundamental subspaces
associated with a finite matrix, together with prefix linear-independence criteria, finite
orthonormal basis construction for subspaces of `n → ℝ`, and real complementary decomposition for
the canonical dot-product orthogonal complement `Submodule.dotOrthogonal`
(`PaperLib.Algebra.Tropical.Hypersurface.Defs`):

1. **Prefix linear independence and subspace orthonormal bases**:
   `LinearIndependent.iff_not_mem_span_prev` characterizes linear independence of a finite family
   `a : Fin m → V` over a field `K` via non-membership of each vector in the span of preceding
   vectors; `Submodule.exists_orthonormalBasis_dotProduct` equips every submodule `V ≤ (n → ℝ)`
   with an orthonormal basis of length `Module.finrank ℝ V` with respect to `dotProduct`.
2. **Real direct-sum decomposition for `Submodule.dotOrthogonal`**:
   extending `Submodule.dotOrthogonal` (`dotOrthogonal_def`, `mem_dotOrthogonal_iff`,
   `finrank_add_finrank_dotOrthogonal`, `dotOrthogonal_dotOrthogonal`), we prove trivial
   intersection (`Submodule.disjoint_dotOrthogonal`) and spanning decomposition
   (`Submodule.sup_dotOrthogonal`) over `ℝ` for arbitrary finite index types `n`.
3. **The four fundamental subspaces, rank, and outer products**:
   `Matrix.colSpace`, `Matrix.rowSpace`, `Matrix.nullSpace`, `Matrix.leftNullSpace`, and
   `Matrix.IsFullRank`, together with span identifications, row/column rank equality, full-rank
   characterization `Matrix.isFullRank_iff_linearIndependent_cols_or_rows`, general-field
   rank-one outer-product theorem `Matrix.rank_vecMulVec_eq_one_of_ne_zero`, rank-nullity
   identities, and the four Fundamental Theorem of Linear Algebra orthogonal-complement dualities
   with respect to `Submodule.dotOrthogonal` over general commutative semirings and fields.
4. **Concrete witnesses**:
   a `2 × 3` rank-2 real matrix verifying full row rank, dimensions, and orthogonal complement
   identities, and a `2 × 2` rank-1 outer product witness.

## Main declarations

* `LinearIndependent.iff_not_mem_span_prev`, `Submodule.exists_orthonormalBasis_dotProduct`.
* `Submodule.disjoint_dotOrthogonal`, `Submodule.sup_dotOrthogonal`.
* `Matrix.colSpace`, `Matrix.colSpace_def`, `Matrix.mem_colSpace_iff`,
  `Matrix.rowSpace`, `Matrix.rowSpace_def`, `Matrix.mem_rowSpace_iff`,
  `Matrix.nullSpace`, `Matrix.nullSpace_def`, `Matrix.mem_nullSpace_iff`,
  `Matrix.leftNullSpace`, `Matrix.leftNullSpace_def`, `Matrix.mem_leftNullSpace_iff`,
  `Matrix.IsFullRank`, `Matrix.isFullRank_def`, `Matrix.isFullRank_iff`.
* `Matrix.colSpace_eq_span_cols`, `Matrix.rowSpace_eq_span_rows`,
  `Matrix.rank_eq_finrank_colSpace`, `Matrix.rank_eq_finrank_rowSpace`,
  `Matrix.finrank_colSpace`, `Matrix.finrank_rowSpace`,
  `Matrix.isFullRank_iff_linearIndependent_cols_or_rows`,
  `Matrix.rank_vecMulVec_eq_one_of_ne_zero`.
* `Matrix.finrank_add_rank_nullSpace`, `Matrix.finrank_nullSpace`,
  `Matrix.finrank_add_rank_leftNullSpace`, `Matrix.finrank_leftNullSpace`,
  `Matrix.mem_dotOrthogonal_colSpace_iff`,
  `Matrix.leftNullSpace_eq_dotOrthogonal_colSpace`,
  `Matrix.nullSpace_eq_dotOrthogonal_rowSpace`,
  `Matrix.colSpace_eq_dotOrthogonal_leftNullSpace`,
  `Matrix.rowSpace_eq_dotOrthogonal_nullSpace`.
* `Matrix.ftla_two_by_three_witness`, `Matrix.rank_vecMulVec_two_by_two_witness`.
-/

public section

/-! ### Prefix linear independence and orthonormal bases of real coordinate subspaces -/

section PrefixLinearIndependent

namespace LinearIndependent

private lemma image_lt_castSucc {V : Type*} {m : ℕ} (a : Fin (m + 1) → V) (j : Fin m) :
    a '' {k : Fin (m + 1) | k < j.castSucc} =
      (Fin.init a) '' {k : Fin m | k < j} := by
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hkm : k.val < m := Nat.lt_trans hk j.isLt
    refine ⟨⟨k.val, hkm⟩, hk, ?_⟩
    simp [Fin.init]
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k.castSucc, hk, rfl⟩

private lemma image_lt_last {V : Type*} {m : ℕ} (a : Fin (m + 1) → V) :
    a '' {k : Fin (m + 1) | k < Fin.last m} = Set.range (Fin.init a) := by
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨k.val, hk⟩, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k.castSucc, k.isLt, rfl⟩

/-- A finite family `a : Fin m → V` over a field `K` is linearly independent if and only if each
`a i` lies outside the `K`-span of the preceding vectors `{a j | j < i}`. -/
theorem iff_not_mem_span_prev
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {m : ℕ} (a : Fin m → V) :
    LinearIndependent K a ↔
      ∀ i : Fin m, a i ∉ Submodule.span K (a '' {j : Fin m | j < i}) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [linearIndependent_finSucc', ih (Fin.init a), Fin.forall_fin_succ']
    refine and_congr (forall_congr' fun j ↦ ?_) ?_
    · rw [image_lt_castSucc, Fin.init]
    · rw [image_lt_last]

end LinearIndependent

end PrefixLinearIndependent

section OrthonormalSubmodule

open scoped RealInnerProductSpace

namespace Submodule

/-- Every submodule `V` of `n → ℝ` (`Fintype n`) admits an orthonormal basis of length
`Module.finrank ℝ V` with respect to `dotProduct`. -/
theorem exists_orthonormalBasis_dotProduct
    {n : Type*} [Fintype n] (V : Submodule ℝ (n → ℝ)) :
    ∃ b : Fin (Module.finrank ℝ V) → (n → ℝ),
      (∀ i, b i ∈ V) ∧
      Submodule.span ℝ (Set.range b) = V ∧
      LinearIndependent ℝ b ∧
      ∀ i j, b i ⬝ᵥ b j = if i = j then 1 else 0 := by
  classical
  let e : EuclideanSpace ℝ n ≃ₗ[ℝ] (n → ℝ) := WithLp.linearEquiv 2 ℝ (n → ℝ)
  let W : Submodule ℝ (EuclideanSpace ℝ n) := V.comap e.toLinearMap
  let bW := stdOrthonormalBasis ℝ W
  have hrank : Module.finrank ℝ W = Module.finrank ℝ V := by
    have hmap : W.map e.toLinearMap = V := Submodule.map_comap_eq_self (by simp [e.range])
    rw [← hmap]
    exact (LinearEquiv.finrank_map_eq e W).symm
  let f : Fin (Module.finrank ℝ V) ≃ Fin (Module.finrank ℝ W) :=
    finCongr hrank.symm
  let b : Fin (Module.finrank ℝ V) → (n → ℝ) := fun i ↦ e (bW (f i)).val
  have hb_mem : ∀ i, b i ∈ V := fun i ↦ (bW (f i)).property
  have hbW_span : Submodule.span ℝ (Set.range fun i ↦ (bW (f i)).val) = W := by
    have hrange : (Set.range fun i ↦ (bW (f i)).val) =
        W.subtype '' Set.range fun i ↦ bW.toBasis i := by
      ext x
      simp only [Set.mem_range, Set.mem_image, Submodule.coe_subtype, OrthonormalBasis.coe_toBasis]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨bW (f i), ⟨f i, rfl⟩, rfl⟩
      · rintro ⟨y, ⟨j, rfl⟩, rfl⟩
        exact ⟨f.symm j, by simp⟩
    rw [hrange, ← Submodule.map_span, bW.toBasis.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  have hb_span : Submodule.span ℝ (Set.range b) = V := by
    have hmap : W.map e.toLinearMap = V := Submodule.map_comap_eq_self (by simp [e.range])
    have hrange : Set.range b = e.toLinearMap '' Set.range fun i ↦ (bW (f i)).val := by
      ext x
      simp [b]
    rw [hrange, ← Submodule.map_span, hbW_span, hmap]
  have hb_li : LinearIndependent ℝ b := by
    have hliW : LinearIndependent ℝ (fun i ↦ bW (f i)) :=
      bW.toBasis.linearIndependent.comp f f.injective
    have hliE : LinearIndependent ℝ (fun i ↦ ((bW (f i) : W) : EuclideanSpace ℝ n)) :=
      hliW.map' W.subtype (Submodule.ker_subtype W)
    exact hliE.map' e.toLinearMap (LinearEquiv.ker e)
  have hb_orth : ∀ i j, b i ⬝ᵥ b j = if i = j then 1 else 0 := by
    intro i j
    have hdot : b i ⬝ᵥ b j = ⟪(bW (f i) : EuclideanSpace ℝ n), bW (f j)⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rfl
    rw [hdot]
    change ⟪bW (f i), bW (f j)⟫ = if i = j then 1 else 0
    rw [orthonormal_iff_ite.mp bW.orthonormal (f i) (f j)]
    simp [f.apply_eq_iff_eq]
  exact ⟨b, hb_mem, hb_span, hb_li, hb_orth⟩

end Submodule

end OrthonormalSubmodule

/-! ### Real direct-sum decomposition for `Submodule.dotOrthogonal` -/

namespace Submodule

section DotOrthogonalReal

open scoped RealInnerProductSpace

variable {n : Type*} [Fintype n]

/-- Every submodule `V ≤ (n → ℝ)` intersects its dot-product orthogonal complement
`V.dotOrthogonal` trivially. -/
theorem disjoint_dotOrthogonal (V : Submodule ℝ (n → ℝ)) :
    Disjoint V V.dotOrthogonal := by
  rw [disjoint_iff, eq_bot_iff]
  rintro x ⟨hxV, hxO⟩
  have hdot : x ⬝ᵥ x = 0 := (mem_dotOrthogonal_iff.mp hxO) x hxV
  rw [dotProduct_self_eq_zero] at hdot
  simpa [Submodule.mem_bot] using hdot

private lemma map_symm_orthogonal_eq_dotOrthogonal (V : Submodule ℝ (n → ℝ)) :
    (V.map (WithLp.linearEquiv 2 ℝ (n → ℝ)).symm.toLinearMap)ᗮ.map
        (WithLp.linearEquiv 2 ℝ (n → ℝ)).toLinearMap =
      V.dotOrthogonal := by
  let e : (n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ n := (WithLp.linearEquiv 2 ℝ (n → ℝ)).symm
  ext v
  simp only [Submodule.mem_map, Submodule.mem_orthogonal, mem_dotOrthogonal_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩ u hu
    have hdot := hw (e u) (Submodule.mem_map.mpr ⟨u, hu, rfl⟩)
    change u ⬝ᵥ w.ofLp = 0
    have hinner : u ⬝ᵥ w.ofLp = ⟪WithLp.toLp 2 u, w⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [hinner]
    exact hdot
  · intro hv
    refine ⟨e v, ?_, e.symm_apply_apply v⟩
    rintro w hw
    rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩
    change ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫ = 0
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    exact hv u hu

/-- Every submodule `V ≤ (n → ℝ)` and its dot-product orthogonal complement `V.dotOrthogonal`
span the ambient space `n → ℝ`. -/
theorem sup_dotOrthogonal (V : Submodule ℝ (n → ℝ)) :
    V ⊔ V.dotOrthogonal = ⊤ := by
  let e : (n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ n := (WithLp.linearEquiv 2 ℝ (n → ℝ)).symm
  let W : Submodule ℝ (EuclideanSpace ℝ n) := V.map e.toLinearMap
  have hW_sup : W ⊔ Wᗮ = ⊤ := W.isCompl_orthogonal.sup_eq_top
  have hmap := congrArg (Submodule.map e.symm.toLinearMap) hW_sup
  rw [Submodule.map_sup, Submodule.map_top, LinearMap.range_eq_top.mpr e.symm.surjective] at hmap
  have hV : W.map e.symm.toLinearMap = V := by
    ext v
    simp [W, e]
  have hO : Wᗮ.map e.symm.toLinearMap = V.dotOrthogonal :=
    map_symm_orthogonal_eq_dotOrthogonal V
  rw [hV, hO] at hmap
  exact hmap

end DotOrthogonalReal

end Submodule

/-! ### The four fundamental subspaces, rank identities, and real FTLA duality -/

namespace Matrix

section FundamentalSubspacesDefs

variable {m n R : Type*} [CommSemiring R]

/-- The column space of `A : Matrix m n R`, defined as `LinearMap.range A.mulVecLin`. -/
def colSpace [Fintype n] (A : Matrix m n R) : Submodule R (m → R) :=
  LinearMap.range A.mulVecLin

/-- Definitional equation for `Matrix.colSpace`. -/
theorem colSpace_def [Fintype n] (A : Matrix m n R) :
    A.colSpace = LinearMap.range A.mulVecLin := by
  rfl

/-- Membership in `A.colSpace` holds iff `v = A *ᵥ x` for some `x : n → R`. -/
@[simp]
theorem mem_colSpace_iff [Fintype n] (A : Matrix m n R) (v : m → R) :
    v ∈ A.colSpace ↔ ∃ x : n → R, A *ᵥ x = v :=
  Iff.rfl

/-- The row space of `A : Matrix m n R`, defined as `LinearMap.range Aᵀ.mulVecLin`. -/
def rowSpace [Fintype m] (A : Matrix m n R) : Submodule R (n → R) :=
  LinearMap.range Aᵀ.mulVecLin

/-- Definitional equation for `Matrix.rowSpace`. -/
theorem rowSpace_def [Fintype m] (A : Matrix m n R) :
    A.rowSpace = LinearMap.range Aᵀ.mulVecLin := by
  rfl

/-- Membership in `A.rowSpace` holds iff `w = Aᵀ *ᵥ y` for some `y : m → R`. -/
@[simp]
theorem mem_rowSpace_iff [Fintype m] (A : Matrix m n R) (w : n → R) :
    w ∈ A.rowSpace ↔ ∃ y : m → R, Aᵀ *ᵥ y = w :=
  Iff.rfl

/-- The right null space of `A : Matrix m n R`, defined as `LinearMap.ker A.mulVecLin`. -/
def nullSpace [Fintype n] (A : Matrix m n R) : Submodule R (n → R) :=
  LinearMap.ker A.mulVecLin

/-- Definitional equation for `Matrix.nullSpace`. -/
theorem nullSpace_def [Fintype n] (A : Matrix m n R) :
    A.nullSpace = LinearMap.ker A.mulVecLin := by
  rfl

/-- Membership in `A.nullSpace` holds iff `A *ᵥ x = 0`. -/
@[simp]
theorem mem_nullSpace_iff [Fintype n] (A : Matrix m n R) (x : n → R) :
    x ∈ A.nullSpace ↔ A *ᵥ x = 0 :=
  Iff.rfl

/-- The left null space of `A : Matrix m n R`, defined as `LinearMap.ker Aᵀ.mulVecLin`. -/
def leftNullSpace [Fintype m] (A : Matrix m n R) : Submodule R (m → R) :=
  LinearMap.ker Aᵀ.mulVecLin

/-- Definitional equation for `Matrix.leftNullSpace`. -/
theorem leftNullSpace_def [Fintype m] (A : Matrix m n R) :
    A.leftNullSpace = LinearMap.ker Aᵀ.mulVecLin := by
  rfl

/-- Membership in `A.leftNullSpace` holds iff `Aᵀ *ᵥ y = 0`. -/
@[simp]
theorem mem_leftNullSpace_iff [Fintype m] (A : Matrix m n R) (y : m → R) :
    y ∈ A.leftNullSpace ↔ Aᵀ *ᵥ y = 0 :=
  Iff.rfl

/-- A matrix `A : Matrix m n R` has full rank when `A.rank = min (Fintype.card m) (Fintype.card n)`.
-/
def IsFullRank [Fintype m] [Fintype n] (A : Matrix m n R) : Prop :=
  A.rank = min (Fintype.card m) (Fintype.card n)

/-- Definitional equality for `Matrix.IsFullRank`. -/
theorem isFullRank_def [Fintype m] [Fintype n] (A : Matrix m n R) :
    A.IsFullRank = (A.rank = min (Fintype.card m) (Fintype.card n)) := by
  rfl

/-- Characterization of `Matrix.IsFullRank`. -/
@[simp]
theorem isFullRank_iff [Fintype m] [Fintype n] (A : Matrix m n R) :
    A.IsFullRank ↔ A.rank = min (Fintype.card m) (Fintype.card n) :=
  Iff.rfl

/-- The column space of `A` equals the `R`-span of the columns of `A`. -/
theorem colSpace_eq_span_cols [Fintype n] (A : Matrix m n R) :
    A.colSpace = Submodule.span R (Set.range A.col) := by
  rw [colSpace_def, Matrix.range_mulVecLin]

/-- The row space of `A` equals the `R`-span of the rows of `A`. -/
theorem rowSpace_eq_span_rows [Fintype m] (A : Matrix m n R) :
    A.rowSpace = Submodule.span R (Set.range A.row) := by
  rw [rowSpace_def, Matrix.range_mulVecLin, col_transpose]

/-- The matrix rank equals the finite dimension of `A.colSpace`. -/
theorem rank_eq_finrank_colSpace [Fintype n] (A : Matrix m n R) :
    A.rank = Module.finrank R A.colSpace :=
  (Matrix.finrank_range_mulVecLin A).symm

/-- The finite dimension of `A.colSpace` equals `A.rank`. -/
theorem finrank_colSpace [Fintype n] (A : Matrix m n R) :
    Module.finrank R A.colSpace = A.rank :=
  Matrix.finrank_range_mulVecLin A

end FundamentalSubspacesDefs

section FieldRank

variable {m n K : Type*} [Field K]

/-- Over a field `K`, the matrix rank equals the finite dimension of `A.rowSpace`. -/
theorem rank_eq_finrank_rowSpace [Fintype m] [Finite n] (A : Matrix m n K) :
    A.rank = Module.finrank K A.rowSpace := by
  rw [← Matrix.rank_transpose, rank_eq_finrank_colSpace, colSpace_def, rowSpace_def]

/-- Over a field `K`, the finite dimension of `A.rowSpace` equals `A.rank`. -/
theorem finrank_rowSpace [Fintype m] [Finite n] (A : Matrix m n K) :
    Module.finrank K A.rowSpace = A.rank :=
  (rank_eq_finrank_rowSpace A).symm

/-- Over a field `K`, `A` has full rank if and only if either its columns or its rows are
linearly independent. -/
theorem isFullRank_iff_linearIndependent_cols_or_rows
    [Fintype m] [Fintype n] (A : Matrix m n K) :
    A.IsFullRank ↔ LinearIndependent K A.col ∨ LinearIndependent K A.row := by
  have hcol : A.rank = Fintype.card n ↔ LinearIndependent K A.col := by
    rw [← finrank_span_range_col, linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      eq_comm]
  have hrow : A.rank = Fintype.card m ↔ LinearIndependent K A.row := by
    rw [← finrank_span_range_row, linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      eq_comm]
  have hle_m : A.rank ≤ Fintype.card m := rank_le_card_height A
  have hle_n : A.rank ≤ Fintype.card n := rank_le_card_width A
  rw [isFullRank_iff, ← hcol, ← hrow]
  constructor
  · intro hfull
    rw [hfull]
    rcases min_choice (Fintype.card m) (Fintype.card n) with h | h
    · exact Or.inr h
    · exact Or.inl h
  · rintro (hcn | hcm)
    · rw [hcn] at hle_m ⊢
      exact (min_eq_right hle_m).symm
    · rw [hcm] at hle_n ⊢
      exact (min_eq_left hle_n).symm

/-- Over any field `K`, the outer product `Matrix.vecMulVec u v` of nonzero vectors `u : m → K`
and `v : n → K` has rank `1`. -/
theorem rank_vecMulVec_eq_one_of_ne_zero [Finite n]
    {u : m → K} {v : n → K} (hu : u ≠ 0) (hv : v ≠ 0) :
    (vecMulVec u v).rank = 1 := by
  classical
  have : Fintype n := Fintype.ofFinite n
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hu
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hv
  change u a ≠ 0 at ha
  change v b ≠ 0 at hb
  have hne : vecMulVec u v *ᵥ Pi.single b 1 ≠ 0 := by
    intro h0
    have hab : (vecMulVec u v *ᵥ Pi.single b 1) a = 0 := by rw [h0]; rfl
    simp [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.single_apply] at hab
    exact hab.elim ha hb
  have hpos : 0 < (vecMulVec u v).rank := by
    rw [← Matrix.finrank_range_mulVecLin, Module.finrank_pos_iff]
    exact ⟨⟨⟨(vecMulVec u v).mulVecLin (Pi.single b 1), Pi.single b 1, rfl⟩,
      0, fun h ↦ hne (congrArg Subtype.val h)⟩⟩
  have hle : (vecMulVec u v).rank ≤ 1 := Matrix.rank_vecMulVec_le u v
  omega

/-- Rank–nullity identity for the right null space:
`Module.finrank K A.nullSpace + A.rank = Fintype.card n`. -/
theorem finrank_add_rank_nullSpace [Fintype n] (A : Matrix m n K) :
    Module.finrank K A.nullSpace + A.rank = Fintype.card n := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h
  rw [nullSpace_def, rank_eq_finrank_colSpace, colSpace_def]
  omega

/-- Over a field `K`, `Module.finrank K A.nullSpace = Fintype.card n - A.rank`. -/
theorem finrank_nullSpace [Fintype n] (A : Matrix m n K) :
    Module.finrank K A.nullSpace = Fintype.card n - A.rank := by
  have h := finrank_add_rank_nullSpace A
  omega

/-- Rank–nullity identity for the left null space:
`Module.finrank K A.leftNullSpace + A.rank = Fintype.card m`. -/
theorem finrank_add_rank_leftNullSpace [Fintype m] [Finite n] (A : Matrix m n K) :
    Module.finrank K A.leftNullSpace + A.rank = Fintype.card m := by
  have h := LinearMap.finrank_range_add_finrank_ker Aᵀ.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h
  rw [leftNullSpace_def, rank_eq_finrank_rowSpace, rowSpace_def]
  omega

/-- Over a field `K`, `Module.finrank K A.leftNullSpace = Fintype.card m - A.rank`. -/
theorem finrank_leftNullSpace [Fintype m] [Finite n] (A : Matrix m n K) :
    Module.finrank K A.leftNullSpace = Fintype.card m - A.rank := by
  have h := finrank_add_rank_leftNullSpace A
  omega

end FieldRank

section FTLAOrthogonality

/-- A vector `y : m → R` lies in the dot-product orthogonal complement of `A.colSpace` if and
only if `Aᵀ *ᵥ y = 0`. -/
theorem mem_dotOrthogonal_colSpace_iff {m n R : Type*} [Fintype m] [Fintype n] [CommSemiring R]
    (A : Matrix m n R) (y : m → R) :
    y ∈ A.colSpace.dotOrthogonal ↔ Aᵀ *ᵥ y = 0 := by
  classical
  rw [Submodule.mem_dotOrthogonal_iff]
  constructor
  · intro hy
    ext j
    have hxj : A *ᵥ Pi.single j (1 : R) ∈ A.colSpace :=
      (mem_colSpace_iff A _).mpr ⟨Pi.single j 1, rfl⟩
    have h0 := hy (A *ᵥ Pi.single j 1) hxj
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_single, mul_one] at h0
    exact h0
  · intro hy u hu
    obtain ⟨x, rfl⟩ := (mem_colSpace_iff A u).mp hu
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hy, zero_dotProduct]

/-- Fundamental Theorem of Linear Algebra (I): the left null space of `A` equals the dot-product
orthogonal complement of its column space. -/
theorem leftNullSpace_eq_dotOrthogonal_colSpace {m n R : Type*} [Fintype m] [Fintype n]
    [CommSemiring R] (A : Matrix m n R) :
    A.leftNullSpace = A.colSpace.dotOrthogonal := by
  ext y
  rw [mem_leftNullSpace_iff, mem_dotOrthogonal_colSpace_iff]

/-- Fundamental Theorem of Linear Algebra (II): the right null space of `A` equals the dot-product
orthogonal complement of its row space. -/
theorem nullSpace_eq_dotOrthogonal_rowSpace {m n R : Type*} [Fintype m] [Fintype n]
    [CommSemiring R] (A : Matrix m n R) :
    A.nullSpace = A.rowSpace.dotOrthogonal := by
  rw [nullSpace_def, rowSpace_def]
  have h := leftNullSpace_eq_dotOrthogonal_colSpace Aᵀ
  simpa [leftNullSpace_def, colSpace_def] using h

/-- Fundamental Theorem of Linear Algebra (III): over a field `K`, the column space of `A` equals
the dot-product orthogonal complement of its left null space. -/
theorem colSpace_eq_dotOrthogonal_leftNullSpace {m n K : Type*} [Fintype m] [Fintype n]
    [Field K] (A : Matrix m n K) :
    A.colSpace = A.leftNullSpace.dotOrthogonal := by
  rw [leftNullSpace_eq_dotOrthogonal_colSpace, Submodule.dotOrthogonal_dotOrthogonal]

/-- Fundamental Theorem of Linear Algebra (IV): over a field `K`, the row space of `A` equals the
dot-product orthogonal complement of its right null space. -/
theorem rowSpace_eq_dotOrthogonal_nullSpace {m n K : Type*} [Fintype m] [Fintype n]
    [Field K] (A : Matrix m n K) :
    A.rowSpace = A.nullSpace.dotOrthogonal := by
  rw [nullSpace_eq_dotOrthogonal_rowSpace, Submodule.dotOrthogonal_dotOrthogonal]

end FTLAOrthogonality

/-! ### Concrete witnesses -/

section Witnesses

/-- Concrete `2 × 3` rank-2 real matrix witness verifying full row rank, exact fundamental
subspace dimensions (`2`, `2`, `1`, `0`), nontrivial null-space vector orthogonality, and all
four FTLA orthogonal-complement identities. -/
theorem ftla_two_by_three_witness :
    let A : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 1 then 0 else 1)
        else (if j = 0 then 0 else 1)
    let v : Fin 3 → ℝ := ![1, 1, -1]
    A.rank = 2 ∧
    A.IsFullRank ∧
    Module.finrank ℝ A.colSpace = 2 ∧
    Module.finrank ℝ A.rowSpace = 2 ∧
    Module.finrank ℝ A.nullSpace = 1 ∧
    Module.finrank ℝ A.leftNullSpace = 0 ∧
    v ≠ 0 ∧
    v ∈ A.nullSpace ∧
    v ∈ A.rowSpace.dotOrthogonal ∧
    A.leftNullSpace = A.colSpace.dotOrthogonal ∧
    A.rowSpace = A.nullSpace.dotOrthogonal := by
  intro A v
  have hrow_li : LinearIndependent ℝ A.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two,
      Matrix.row_apply, A] at h0 h1
    intro i
    fin_cases i
    · simpa using h0
    · simpa using h1
  have hrank : A.rank = 2 := by
    simpa [Fintype.card_fin] using hrow_li.rank_matrix
  have hfull : A.IsFullRank := by
    rw [isFullRank_iff, hrank]
    simp
  have hv_ne : v ≠ 0 := by
    intro h0
    have h := congrFun h0 0
    norm_num [v] at h
  have hv_null : v ∈ A.nullSpace := by
    rw [mem_nullSpace_iff]
    ext i
    fin_cases i <;>
      simp [A, v, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hv_orth : v ∈ A.rowSpace.dotOrthogonal := by
    rw [← nullSpace_eq_dotOrthogonal_rowSpace]
    exact hv_null
  refine ⟨hrank, hfull, ?_, ?_, ?_, ?_, hv_ne, hv_null, hv_orth,
    leftNullSpace_eq_dotOrthogonal_colSpace A,
    rowSpace_eq_dotOrthogonal_nullSpace A⟩
  · rw [finrank_colSpace, hrank]
  · rw [finrank_rowSpace, hrank]
  · rw [finrank_nullSpace, hrank]; decide
  · rw [finrank_leftNullSpace, hrank]; decide

/-- Concrete `2 × 2` rank-1 outer product witness `vecMulVec ![1, 2] ![3, -1]` over `ℝ`,
verifying rank `1`, non-full rank, nullity `1`, left nullity `1`, and explicit nonzero vectors
in the right and left null spaces and orthogonal complements. -/
theorem rank_vecMulVec_two_by_two_witness :
    let u : Fin 2 → ℝ := ![1, 2]
    let v : Fin 2 → ℝ := ![3, -1]
    let A : Matrix (Fin 2) (Fin 2) ℝ := vecMulVec u v
    let x : Fin 2 → ℝ := ![1, 3]
    let y : Fin 2 → ℝ := ![2, -1]
    A.rank = 1 ∧
    ¬ A.IsFullRank ∧
    Module.finrank ℝ A.nullSpace = 1 ∧
    Module.finrank ℝ A.leftNullSpace = 1 ∧
    x ≠ 0 ∧ x ∈ A.nullSpace ∧ x ∈ A.rowSpace.dotOrthogonal ∧
    y ≠ 0 ∧ y ∈ A.leftNullSpace ∧ y ∈ A.colSpace.dotOrthogonal := by
  intro u v A x y
  have hu : u ≠ 0 := by
    intro h0
    have h := congrFun h0 0
    norm_num [u] at h
  have hv : v ≠ 0 := by
    intro h0
    have h := congrFun h0 0
    norm_num [v] at h
  have hrank : A.rank = 1 := rank_vecMulVec_eq_one_of_ne_zero hu hv
  have hnotfull : ¬ A.IsFullRank := by
    rw [isFullRank_iff, hrank]
    decide
  have hx_ne : x ≠ 0 := by
    intro h0
    have h := congrFun h0 0
    norm_num [x] at h
  have hy_ne : y ≠ 0 := by
    intro h0
    have h := congrFun h0 0
    norm_num [y] at h
  have hx_null : x ∈ A.nullSpace := by
    rw [mem_nullSpace_iff]
    ext i
    fin_cases i <;>
      simp [A, u, v, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hy_lnull : y ∈ A.leftNullSpace := by
    rw [mem_leftNullSpace_iff]
    ext j
    fin_cases j <;>
      simp [A, u, v, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  refine ⟨hrank, hnotfull, ?_, ?_, hx_ne, hx_null, ?_, hy_ne, hy_lnull, ?_⟩
  · rw [finrank_nullSpace, hrank]; decide
  · rw [finrank_leftNullSpace, hrank]; decide
  · rw [← nullSpace_eq_dotOrthogonal_rowSpace]; exact hx_null
  · rw [← leftNullSpace_eq_dotOrthogonal_colSpace]; exact hy_lnull

end Witnesses

end Matrix
