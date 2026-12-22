module

public import PaperLib.RingTheory.UnimodularRow.BassStableRange
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Succ
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic

import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Lower-Triangular Matrix Groups and Vaserstein–Wheland Decomposition

This module develops lower-triangular and lower-unitriangular subgroups of $\mathrm{GL}_m(R)$ and
the constructive Vaserstein–Wheland three-factor decompositions over commutative rings of Bass
stable range one (`Ring.HasStableRangeOne R`), inside `namespace Matrix`:

1. **Lower-triangular and lower-unitriangular matrix groups**:
   `Matrix.IsLowerUnitriangular`, `Matrix.lowerTriangularGroup`,
   `Matrix.lowerUnitriangularGroup`, order-reversing reindexing equivalence with
   `Matrix.IsUpperUnitriangular`, inverse-transpose identifications with
   `TauCeti.upperTriangularGroup` and `TauCeti.upperUnitriangularGroup`, and surjectivity of
   entrywise base change along arbitrary surjective commutative ring homomorphisms.
2. **Vaserstein–Wheland three-factor decompositions**:
   constructive inductive proof of $\mathrm{GL}_n(R) =
   \mathrm{UT}_n(R)\,\mathrm{U}_n^{\mathrm{lw}}(R)\,\mathrm{U}_n^{\mathrm{up}}(R)$
   and its inverse-transpose dual $\mathrm{GL}_n(R) =
   \mathrm{LT}_n(R)\,\mathrm{U}_n^{\mathrm{up}}(R)\,\mathrm{U}_n^{\mathrm{lw}}(R)$
   over any commutative ring of Bass stable range one (`Ring.HasStableRangeOne R`).

## Main declarations

- `Matrix.IsLowerUnitriangular`, `Matrix.isLowerUnitriangular_def`,
  `Matrix.IsLowerUnitriangular.toGL`, `Matrix.lowerTriangularGroup`,
  `Matrix.lowerUnitriangularGroup`, `Matrix.LowerTriangularGroup.mem_iff`,
  `Matrix.LowerUnitriangularGroup.mem_iff`, `Matrix.LowerUnitriangularGroup.ext`,
  `Matrix.lowerTriangularGroupEquivUpper`, `Matrix.lowerUnitriangularGroupEquivUpper`,
  `Matrix.upperUnitriangularGroup_map_surjective`,
  `Matrix.LowerUnitriangularGroup.map_surjective`.
- `Matrix.exists_upperTri_mul_lowerUnitri_mul_upperUnitri_of_hasStableRangeOne`,
  `Matrix.exists_lowerTri_mul_upperUnitri_mul_lowerUnitri_of_hasStableRangeOne`.

## References

* V. A. Bovdi, V. P. Shchedryk, *Generating solutions of a linear equation and structure of
  elements of the Zelisko group*, arXiv:2104.11439 (2021) (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace Matrix

open TauCeti

/-! ### Lower-triangular and lower-unitriangular matrix groups -/

section LowerUnitriangular

variable {m R : Type*}

/-- A square matrix over an ordered index type `m` is **lower unitriangular** if it is lower
triangular (all entries strictly above the diagonal vanish) and every diagonal entry is one. -/
def IsLowerUnitriangular [LT m] [Zero R] [One R] (M : Matrix m m R) : Prop :=
  M.IsLowerTriangular ∧ ∀ i : m, M i i = 1

/-- Definitional unfolding of `Matrix.IsLowerUnitriangular`. -/
@[simp, grind =]
theorem isLowerUnitriangular_def [LT m] [Zero R] [One R] (M : Matrix m m R) :
    M.IsLowerUnitriangular ↔ M.IsLowerTriangular ∧ ∀ i : m, M i i = 1 :=
  Iff.rfl

/-- A lower-unitriangular matrix is lower triangular. -/
theorem IsLowerUnitriangular.isLowerTriangular [LT m] [Zero R] [One R]
    {M : Matrix m m R} (hM : M.IsLowerUnitriangular) : M.IsLowerTriangular :=
  hM.1

/-- Every diagonal entry of a lower-unitriangular matrix is one. -/
theorem IsLowerUnitriangular.apply_diag [LT m] [Zero R] [One R]
    {M : Matrix m m R} (hM : M.IsLowerUnitriangular) (i : m) : M i i = 1 :=
  hM.2 i

/-- The identity matrix is lower unitriangular. -/
theorem isLowerUnitriangular_one [Preorder m] [DecidableEq m] [Zero R] [One R] :
    IsLowerUnitriangular (1 : Matrix m m R) :=
  ⟨blockTriangular_one, fun i ↦ one_apply_eq i⟩

/-- Applying a zero- and one-preserving map entrywise preserves lower unitriangularity. -/
theorem IsLowerUnitriangular.map {S F : Type*} [LT m] [Zero R] [One R] [Zero S] [One S]
    [FunLike F R S] [ZeroHomClass F R S] [OneHomClass F R S] (f : F)
    {M : Matrix m m R} (hM : M.IsLowerUnitriangular) :
    (M.map f).IsLowerUnitriangular :=
  ⟨hM.1.map f, fun i ↦ by simp [hM.2 i]⟩

/-- Transpose turns lower triangularity into upper triangularity and vice versa. -/
theorem isUpperTriangular_transpose_iff [LT m] [Zero R] {M : Matrix m m R} :
    Mᵀ.IsUpperTriangular ↔ M.IsLowerTriangular := by
  constructor
  · intro h i j hij
    exact h (hij : i < j)
  · intro h i j hij
    exact h (hij : OrderDual.toDual i < OrderDual.toDual j)

/-- Transpose turns lower unitriangularity into upper unitriangularity. -/
theorem isUpperUnitriangular_transpose_iff [LT m] [Zero R] [One R] {M : Matrix m m R} :
    Mᵀ.IsUpperUnitriangular ↔ M.IsLowerUnitriangular := by
  simp [isUpperUnitriangular_def, isLowerUnitriangular_def, isUpperTriangular_transpose_iff]

/-- Two lower-unitriangular matrices are equal if their entries strictly below the diagonal
agree. -/
theorem IsLowerUnitriangular.ext [LinearOrder m] [Zero R] [One R] {M N : Matrix m m R}
    (hM : M.IsLowerUnitriangular) (hN : N.IsLowerUnitriangular)
    (h : ∀ i j, j < i → M i j = N i j) : M = N := by
  ext i j
  rcases lt_trichotomy j i with hij | rfl | hij
  · exact h i j hij
  · exact (hM.apply_diag _).trans (hN.apply_diag _).symm
  · exact (hM.isLowerTriangular hij).trans (hN.isLowerTriangular hij).symm

/-- The determinant of a lower-unitriangular matrix over a commutative ring is one. -/
theorem IsLowerUnitriangular.det_eq_one [Fintype m] [LinearOrder m] [CommRing R]
    {M : Matrix m m R} (hM : M.IsLowerUnitriangular) : M.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular M hM.isLowerTriangular]
  exact Finset.prod_eq_one fun i _ ↦ hM.apply_diag i

/-- Canonical order-reversing involution on any finite linear order `m`. -/
private def revLinearEquiv (m : Type*) [Fintype m] [LinearOrder m] : Equiv.Perm m :=
  (Fintype.orderIsoFinOfCardEq m rfl).toEquiv.symm.trans
    (Fin.revPerm.trans (Fintype.orderIsoFinOfCardEq m rfl).toEquiv)

private lemma revLinearEquiv_lt_iff [Fintype m] [LinearOrder m] {i j : m} :
    revLinearEquiv m i < revLinearEquiv m j ↔ j < i := by
  let e := Fintype.orderIsoFinOfCardEq m rfl
  simp only [revLinearEquiv, Equiv.trans_apply, RelIso.coe_fn_toEquiv, Fin.revPerm_apply,
    OrderIso.lt_iff_lt, Fin.rev_lt_rev]
  exact (e.symm.lt_iff_lt).trans Iff.rfl

private lemma revLinearEquiv_symm_lt_iff [Fintype m] [LinearOrder m] {i j : m} :
    (revLinearEquiv m).symm i < (revLinearEquiv m).symm j ↔ j < i := by
  have h := revLinearEquiv_lt_iff (i := (revLinearEquiv m).symm j) (j := (revLinearEquiv m).symm i)
  simpa only [Equiv.apply_symm_apply] using h.symm

private lemma reindexRingEquiv_rev_isUpperTriangular_iff [Fintype m] [LinearOrder m] [Ring R]
    {M : Matrix m m R} :
    (Matrix.reindexRingEquiv R (revLinearEquiv m) M).IsUpperTriangular ↔ M.IsLowerTriangular := by
  constructor
  · intro h i j hij
    have hij' : i < j := hij
    have h1 := h (revLinearEquiv_lt_iff.mpr hij')
    simpa [reindexRingEquiv, reindex_apply] using h1
  · intro h i j hij
    have hij' : OrderDual.toDual ((revLinearEquiv m).symm j) <
        OrderDual.toDual ((revLinearEquiv m).symm i) :=
      revLinearEquiv_symm_lt_iff.mpr hij
    simpa [reindexRingEquiv, reindex_apply] using h hij'

private lemma reindexRingEquiv_rev_isUpperUnitriangular_iff [Fintype m] [LinearOrder m] [Ring R]
    {M : Matrix m m R} :
    (Matrix.reindexRingEquiv R (revLinearEquiv m) M).IsUpperUnitriangular ↔
      M.IsLowerUnitriangular := by
  simp only [isUpperUnitriangular_def, isLowerUnitriangular_def,
    reindexRingEquiv_rev_isUpperTriangular_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h i
    have hi := h (revLinearEquiv m i)
    simpa [reindexRingEquiv, reindex_apply] using hi
  · intro h i
    simpa [reindexRingEquiv, reindex_apply] using h ((revLinearEquiv m).symm i)

/-- A product of lower-unitriangular matrices is lower unitriangular. -/
theorem IsLowerUnitriangular.mul [Fintype m] [LinearOrder m] [Ring R] {M N : Matrix m m R}
    (hM : M.IsLowerUnitriangular) (hN : N.IsLowerUnitriangular) :
    (M * N).IsLowerUnitriangular := by
  rw [← reindexRingEquiv_rev_isUpperUnitriangular_iff, map_mul]
  exact ((reindexRingEquiv_rev_isUpperUnitriangular_iff.mpr hM).mul
    (reindexRingEquiv_rev_isUpperUnitriangular_iff.mpr hN))

/-- Subtracting `1` from a lower-unitriangular matrix yields a nilpotent matrix. -/
theorem IsLowerUnitriangular.isNilpotent_sub_one [Fintype m] [LinearOrder m] [Ring R]
    {M : Matrix m m R} (hM : M.IsLowerUnitriangular) :
    _root_.IsNilpotent (M - 1) := by
  let φ := Matrix.reindexRingEquiv R (revLinearEquiv m)
  have hU : (φ M).IsUpperUnitriangular :=
    reindexRingEquiv_rev_isUpperUnitriangular_iff.mpr hM
  obtain ⟨k, hk⟩ := hU.isNilpotent_sub_one
  refine ⟨k, φ.injective ?_⟩
  simpa only [map_pow, map_sub, map_one, map_zero] using hk

/-- Package a lower-unitriangular matrix as an element of the general linear group. -/
noncomputable def IsLowerUnitriangular.toGL [Fintype m] [LinearOrder m] [Ring R]
    {M : Matrix m m R} (hM : M.IsLowerUnitriangular) : GL m R :=
  have hMunit : IsUnit M := by
    simpa only [sub_add_cancel] using hM.isNilpotent_sub_one.isUnit_add_one
  hMunit.unit

/-- The matrix underlying `IsLowerUnitriangular.toGL` is the original matrix. -/
@[simp]
theorem IsLowerUnitriangular.coe_toGL [Fintype m] [LinearOrder m] [Ring R]
    {M : Matrix m m R} (hM : M.IsLowerUnitriangular) :
    (hM.toGL : Matrix m m R) = M :=
  IsUnit.unit_spec _

private theorem IsLowerUnitriangular.units_inv [Fintype m] [LinearOrder m] [Ring R]
    (g : GL m R) (hg : (g : Matrix m m R).IsLowerUnitriangular) :
    ((g⁻¹ : GL m R) : Matrix m m R).IsLowerUnitriangular := by
  let φ := Matrix.reindexRingEquiv R (revLinearEquiv m)
  let g' : GL m R := Units.map φ.toMonoidHom g
  have hg' : g' ∈ TauCeti.upperUnitriangularGroup m R :=
    TauCeti.UpperUnitriangularGroup.mem_iff.mpr
      (reindexRingEquiv_rev_isUpperUnitriangular_iff.mpr hg)
  have hinv' : ((g'⁻¹ : GL m R) : Matrix m m R).IsUpperUnitriangular :=
    TauCeti.UpperUnitriangularGroup.mem_iff.mp ((TauCeti.upperUnitriangularGroup m R).inv_mem hg')
  rw [show g'⁻¹ = Units.map φ.toMonoidHom g⁻¹ from (map_inv (Units.map φ.toMonoidHom) g).symm]
    at hinv'
  rw [← reindexRingEquiv_rev_isUpperUnitriangular_iff]
  simpa [g', φ, Units.map] using hinv'

end LowerUnitriangular

section LowerGroups

variable (m : Type*) [Fintype m] [LinearOrder m] (R : Type u)

/-- The lower-triangular subgroup `LT_m(R) ≤ GL_m(R)` of invertible lower-triangular matrices. -/
def lowerTriangularGroup [CommRing R] : Subgroup (GL m R) where
  carrier := {g | (g : Matrix m m R).IsLowerTriangular}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' := by
    intro g h hg hh
    simpa only [Set.mem_ofPred_eq, Units.val_mul] using hg.mul hh
  inv_mem' := by
    intro g hg
    simpa only [Set.mem_ofPred_eq, Matrix.coe_units_inv] using
      Matrix.blockTriangular_inv_of_blockTriangular hg

/-- The lower-unitriangular subgroup `U_m^{lw}(R) ≤ GL_m(R)` of lower-triangular matrices with
diagonal entries equal to one. -/
def lowerUnitriangularGroup [Ring R] : Subgroup (GL m R) where
  carrier := {g | (g : Matrix m m R).IsLowerUnitriangular}
  one_mem' := Matrix.isLowerUnitriangular_one
  mul_mem' := by
    intro g h hg hh
    simpa only [Set.mem_ofPred_eq, Units.val_mul] using hg.mul hh
  inv_mem' := by
    intro g hg
    exact IsLowerUnitriangular.units_inv g hg

namespace LowerTriangularGroup

variable {m R} [CommRing R]

/-- Membership in `Matrix.lowerTriangularGroup` means the underlying matrix is lower
triangular. -/
@[simp, grind =]
theorem mem_iff {g : GL m R} :
    g ∈ lowerTriangularGroup m R ↔ (g : Matrix m m R).IsLowerTriangular := by
  rfl

/-- The matrix underlying an element of `Matrix.lowerTriangularGroup` is lower triangular. -/
theorem isLowerTriangular (g : lowerTriangularGroup m R) :
    ((g : GL m R) : Matrix m m R).IsLowerTriangular := by
  exact g.property

/-- Base change along a commutative ring homomorphism maps `lowerTriangularGroup m R` to
`lowerTriangularGroup m S`. -/
def map {S : Type v} [CommRing S] (φ : R →+* S) :
    lowerTriangularGroup m R →* lowerTriangularGroup m S :=
  ((Matrix.GeneralLinearGroup.map φ).domRestrict (lowerTriangularGroup m R)).codRestrict
    (lowerTriangularGroup m S) fun g ↦ mem_iff.mpr ((isLowerTriangular g).map φ)

/-- Coercion to `GL m S` of `LowerTriangularGroup.map`. -/
@[simp]
theorem coe_map {S : Type v} [CommRing S] (φ : R →+* S) (g : lowerTriangularGroup m R) :
    ((map φ g : lowerTriangularGroup m S) : GL m S) =
      Matrix.GeneralLinearGroup.map φ (g : GL m R) := by
  rfl

end LowerTriangularGroup

namespace LowerUnitriangularGroup

variable {m R}

section Ring

variable [Ring R]

/-- Membership in `Matrix.lowerUnitriangularGroup` means the underlying matrix is lower
unitriangular. -/
@[simp, grind =]
theorem mem_iff {g : GL m R} :
    g ∈ lowerUnitriangularGroup m R ↔ (g : Matrix m m R).IsLowerUnitriangular := by
  rfl

/-- The underlying matrix of an element of `Matrix.lowerUnitriangularGroup` is lower
unitriangular. -/
theorem isLowerUnitriangular (g : lowerUnitriangularGroup m R) :
    ((g : GL m R) : Matrix m m R).IsLowerUnitriangular := by
  exact g.property

/-- A lower-unitriangular matrix is lower triangular. -/
theorem isLowerTriangular (g : lowerUnitriangularGroup m R) :
    ((g : GL m R) : Matrix m m R).IsLowerTriangular :=
  (isLowerUnitriangular g).isLowerTriangular

/-- Every diagonal entry of a lower-unitriangular matrix is one. -/
@[simp]
theorem apply_diag (g : lowerUnitriangularGroup m R) (i : m) :
    ((g : GL m R) : Matrix m m R) i i = 1 :=
  (isLowerUnitriangular g).apply_diag i

/-- Two lower-unitriangular group elements are equal if their entries strictly below the diagonal
agree. -/
@[ext]
theorem ext {g h : lowerUnitriangularGroup m R}
    (heq : ∀ i j, j < i →
      ((g : GL m R) : Matrix m m R) i j = ((h : GL m R) : Matrix m m R) i j) : g = h := by
  apply Subtype.ext
  apply Units.ext
  exact (isLowerUnitriangular g).ext (isLowerUnitriangular h) heq

/-- Packaging a lower-unitriangular matrix via `IsLowerUnitriangular.toGL` lands in
`lowerUnitriangularGroup`. -/
theorem toGL_mem_lowerUnitriangularGroup {M : Matrix m m R} (hM : M.IsLowerUnitriangular) :
    hM.toGL ∈ lowerUnitriangularGroup m R := by
  simpa only [mem_iff, hM.coe_toGL] using hM

end Ring

section CommRing

variable [CommRing R]

/-- Base change along a ring homomorphism preserves lower-unitriangular matrices. -/
def map {S : Type v} [CommRing S] (f : R →+* S) :
    lowerUnitriangularGroup m R →* lowerUnitriangularGroup m S :=
  ((Matrix.GeneralLinearGroup.map f).domRestrict (lowerUnitriangularGroup m R)).codRestrict
    (lowerUnitriangularGroup m S) fun g ↦ mem_iff.mpr ((isLowerUnitriangular g).map f)

/-- Coercion to `GL m S` of `LowerUnitriangularGroup.map`. -/
@[simp]
theorem coe_map {S : Type v} [CommRing S] (f : R →+* S) (g : lowerUnitriangularGroup m R) :
    ((map f g : lowerUnitriangularGroup m S) : GL m S) =
      Matrix.GeneralLinearGroup.map f (g : GL m R) := by
  rfl

/-- Surjective ring homomorphisms induce surjective homomorphisms on lower-unitriangular matrix
groups. -/
theorem map_surjective {S : Type v} [CommRing S] {f : R →+* S} (hf : Function.Surjective f) :
    Function.Surjective (map (m := m) f) := by
  classical
  intro g
  choose pre hpre using fun (x : S) ↦ hf x
  let M : Matrix m m R := Matrix.of fun i j ↦
    if j < i then pre (((g : GL m S) : Matrix m m S) i j) else if i = j then 1 else 0
  have hM : M.IsLowerUnitriangular := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · have hij' : i < j := hij
      simp [M, hij'.not_gt, hij'.ne]
    · simp [M]
  refine ⟨⟨hM.toGL, toGL_mem_lowerUnitriangularGroup hM⟩, ?_⟩
  ext i j hji
  simp [M, hji, hpre]

end CommRing

end LowerUnitriangularGroup

variable {m R}

section InverseTransposeAndSurjective

variable [CommRing R]

/-- The lower-unitriangular group is contained in the lower-triangular group. -/
theorem lowerUnitriangularGroup_le_lowerTriangularGroup :
    lowerUnitriangularGroup m R ≤ lowerTriangularGroup m R :=
  fun _ hg ↦ LowerTriangularGroup.mem_iff.mpr (LowerUnitriangularGroup.mem_iff.mp hg).1

/-- A matrix `g ∈ GL m R` is lower triangular if and only if its inverse-transpose `(g⁻¹)ᵀ` is
upper triangular. -/
theorem mem_lowerTriangularGroup_iff_inverseTranspose_mem {g : GL m R} :
    g ∈ lowerTriangularGroup m R ↔
      Matrix.GeneralLinearGroup.inverseTranspose g ∈ TauCeti.upperTriangularGroup m R := by
  rw [TauCeti.UpperTriangularGroup.mem_iff, Matrix.GeneralLinearGroup.coe_inverseTranspose,
    isUpperTriangular_transpose_iff, ← LowerTriangularGroup.mem_iff]
  exact ((lowerTriangularGroup m R).inv_mem_iff).symm

/-- A matrix `g ∈ GL m R` is lower unitriangular if and only if its inverse-transpose `(g⁻¹)ᵀ` is
upper unitriangular. -/
theorem mem_lowerUnitriangularGroup_iff_inverseTranspose_mem {g : GL m R} :
    g ∈ lowerUnitriangularGroup m R ↔
      Matrix.GeneralLinearGroup.inverseTranspose g ∈ TauCeti.upperUnitriangularGroup m R := by
  rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.GeneralLinearGroup.coe_inverseTranspose,
    isUpperUnitriangular_transpose_iff, ← LowerUnitriangularGroup.mem_iff]
  exact ((lowerUnitriangularGroup m R).inv_mem_iff).symm

/-- Inverse transpose restricts to a group isomorphism between lower- and upper-triangular matrix
groups. -/
def lowerTriangularGroupEquivUpper :
    lowerTriangularGroup m R ≃* TauCeti.upperTriangularGroup m R where
  toFun g := ⟨Matrix.GeneralLinearGroup.inverseTranspose g,
    mem_lowerTriangularGroup_iff_inverseTranspose_mem.mp g.property⟩
  invFun u := ⟨Matrix.GeneralLinearGroup.inverseTranspose u, by
    rw [mem_lowerTriangularGroup_iff_inverseTranspose_mem,
      Matrix.GeneralLinearGroup.inverseTranspose_inverseTranspose]
    exact u.property⟩
  left_inv g := by
    apply Subtype.ext
    exact Matrix.GeneralLinearGroup.inverseTranspose_inverseTranspose _
  right_inv u := by
    apply Subtype.ext
    exact Matrix.GeneralLinearGroup.inverseTranspose_inverseTranspose _
  map_mul' g h := by
    apply Subtype.ext
    exact Matrix.GeneralLinearGroup.inverseTranspose.map_mul _ _

/-- Inverse transpose restricts to a group isomorphism between lower- and upper-unitriangular
matrix groups. -/
def lowerUnitriangularGroupEquivUpper :
    lowerUnitriangularGroup m R ≃* TauCeti.upperUnitriangularGroup m R where
  toFun g := ⟨Matrix.GeneralLinearGroup.inverseTranspose g,
    mem_lowerUnitriangularGroup_iff_inverseTranspose_mem.mp g.property⟩
  invFun u := ⟨Matrix.GeneralLinearGroup.inverseTranspose u, by
    rw [mem_lowerUnitriangularGroup_iff_inverseTranspose_mem,
      Matrix.GeneralLinearGroup.inverseTranspose_inverseTranspose]
    exact u.property⟩
  left_inv g := by
    apply Subtype.ext
    exact Matrix.GeneralLinearGroup.inverseTranspose_inverseTranspose _
  right_inv u := by
    apply Subtype.ext
    exact Matrix.GeneralLinearGroup.inverseTranspose_inverseTranspose _
  map_mul' g h := by
    apply Subtype.ext
    exact Matrix.GeneralLinearGroup.inverseTranspose.map_mul _ _

/-- Every surjective commutative ring homomorphism induces a surjective homomorphism between the
corresponding upper-unitriangular groups. -/
theorem upperUnitriangularGroup_map_surjective {S : Type v} [CommRing S] {f : R →+* S}
    (hf : Function.Surjective f) :
    Function.Surjective (TauCeti.UpperUnitriangularGroup.map (m := m) f) := by
  classical
  intro g
  choose pre hpre using fun (x : S) ↦ hf x
  let M : Matrix m m R := Matrix.of fun i j ↦
    if i < j then pre (((g : GL m S) : Matrix m m S) i j) else if i = j then 1 else 0
  have hM : M.IsUpperUnitriangular := by
    rw [Matrix.isUpperUnitriangular_def]
    refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
    · have hij' : j < i := hji
      simp [M, hij'.not_gt, hij'.ne']
    · simp [M]
  refine ⟨⟨hM.toGL, TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hM⟩, ?_⟩
  ext i j hij
  simp [M, hij, hpre]

end InverseTransposeAndSurjective

end LowerGroups

/-! ### Vaserstein–Wheland three-factor decompositions -/

section VasersteinWheland

private lemma glBlockSucc_mem_upperTriangularGroup {n : ℕ} {R : Type u} [CommRing R]
    {g : GL (Fin n) R} (hg : g ∈ TauCeti.upperTriangularGroup (Fin n) R) :
    TauCeti.glBlockSucc R n g ∈ TauCeti.upperTriangularGroup (Fin (n + 1)) R := by
  rw [TauCeti.UpperTriangularGroup.mem_iff] at hg ⊢
  intro i j hji
  rw [TauCeti.coe_glBlockSucc]
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => exact absurd hji (lt_irrefl _)
    | cast j => simp
  | cast i =>
    induction j using Fin.lastCases with
    | last => exact absurd hji (Fin.castSucc_lt_last i).not_gt
    | cast j =>
      simp only [Matrix.blockSucc_castSucc_castSucc]
      exact hg (Fin.castSucc_lt_castSucc_iff.mp hji)

private lemma glBlockSucc_mem_upperUnitriangularGroup {n : ℕ} {R : Type u} [CommRing R]
    {g : GL (Fin n) R} (hg : g ∈ TauCeti.upperUnitriangularGroup (Fin n) R) :
    TauCeti.glBlockSucc R n g ∈ TauCeti.upperUnitriangularGroup (Fin (n + 1)) R := by
  have htri : TauCeti.glBlockSucc R n g ∈ TauCeti.upperTriangularGroup (Fin (n + 1)) R :=
    glBlockSucc_mem_upperTriangularGroup
      (TauCeti.UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup hg)
  rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def] at hg ⊢
  refine ⟨TauCeti.UpperTriangularGroup.mem_iff.mp htri, fun i ↦ ?_⟩
  induction i using Fin.lastCases with
  | last => simp
  | cast i =>
    rw [TauCeti.coe_glBlockSucc, Matrix.blockSucc_castSucc_castSucc]
    exact hg.2 i

private lemma one_add_sum_single_castSucc_last_isUpperUnitriangular {n : ℕ} {R : Type u}
    [CommRing R] (c : Fin n → R) :
    (1 + ∑ k : Fin n, Matrix.single k.castSucc (Fin.last n) (c k)).IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]
  refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · have hji' : j < i := hji
    simp only [Matrix.add_apply, Matrix.one_apply_ne hji'.ne', zero_add, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    refine Matrix.single_apply_of_ne _ _ _ _ _ fun ⟨hik, hjl⟩ ↦ ?_
    have hij : i < j := by
      rw [← hik, ← hjl]
      exact Fin.castSucc_lt_last k
    exact hij.not_gt hji'
  · simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.sum_apply]
    rw [Finset.sum_eq_zero, add_zero]
    intro k _
    exact Matrix.single_apply_of_ne _ _ _ _ _ fun ⟨hik, hil⟩ ↦
      (Fin.castSucc_lt_last k).ne (hik.trans hil.symm)

private lemma mul_one_add_sum_single_castSucc_last_apply_last {n : ℕ} {R : Type u} [CommRing R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (c : Fin n → R) :
    (A * (1 + ∑ k : Fin n, Matrix.single k.castSucc (Fin.last n) (c k))) (Fin.last n) (Fin.last n) =
      A (Fin.last n) (Fin.last n) + ∑ k : Fin n, A (Fin.last n) k.castSucc * c k := by
  rw [Matrix.mul_add, Matrix.add_apply, Matrix.mul_one, Matrix.mul_sum, Matrix.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single k.castSucc]
  · simp
  · intro m _ hm
    rw [Matrix.single_apply_of_ne _ _ _ _ _ fun ⟨h, _⟩ ↦ hm h.symm, mul_zero]
  · intro hm
    exact absurd (Finset.mem_univ _) hm

private lemma one_add_sum_single_castSucc_last_mul_apply_last {n : ℕ} {R : Type u} [CommRing R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (d : Fin n → R) :
    ∀ i : Fin (n + 1),
      ((1 + ∑ k : Fin n, Matrix.single k.castSucc (Fin.last n) (d k)) * A) i (Fin.last n) =
        A i (Fin.last n) +
          if h : i = Fin.last n then 0 else d (Fin.castPred i h) * A (Fin.last n) (Fin.last n) := by
  intro i
  rw [Matrix.add_mul, Matrix.add_apply, Matrix.one_mul, Matrix.sum_mul, Matrix.sum_apply]
  congr 1
  induction i using Fin.lastCases with
  | last =>
    rw [dite_eq_left rfl]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_eq_zero]
    intro m _
    rw [Matrix.single_apply_of_ne _ _ _ _ _ fun ⟨h1, _⟩ ↦ (Fin.castSucc_lt_last k).ne h1,
      zero_mul]
  | cast i =>
    have hi : i.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last i).ne
    rw [dite_eq_right hi, Fin.castPred_castSucc]
    rw [Finset.sum_eq_single i]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)]
      · simp
      · intro m _ hm
        rw [Matrix.single_apply_of_ne _ _ _ _ _ fun ⟨_, h2⟩ ↦ hm h2.symm, zero_mul]
      · intro hm
        exact absurd (Finset.mem_univ _) hm
    · intro k _ hki
      rw [Matrix.mul_apply, Finset.sum_eq_zero]
      intro m _
      rw [Matrix.single_apply_of_ne _ _ _ _ _ fun ⟨h1, _⟩ ↦
          hki (Fin.castSucc_inj.mp h1), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i) h

/-- **Vaserstein–Wheland three-factor decomposition** (`\mathrm{UT} \cdot \mathrm{LU} \cdot
\mathrm{UU}`): over any commutative ring $R$ of Bass stable range one (`Ring.HasStableRangeOne R`),
every invertible $n \times n$ matrix $A \in \mathrm{GL}_n(R)$ factors as $A = T L U$ with
$T \in \mathrm{UT}_n(R)$ invertible upper triangular, $L \in \mathrm{U}_n^{\mathrm{lw}}(R)$ lower
unitriangular, and $U \in \mathrm{U}_n^{\mathrm{up}}(R)$ upper unitriangular. -/
theorem exists_upperTri_mul_lowerUnitri_mul_upperUnitri_of_hasStableRangeOne
    {R : Type u} [CommRing R] [Ring.HasStableRangeOne R] :
    ∀ (n : ℕ) (A : GL (Fin n) R),
      ∃ T ∈ TauCeti.upperTriangularGroup (Fin n) R,
        ∃ L ∈ lowerUnitriangularGroup (Fin n) R,
          ∃ U ∈ TauCeti.upperUnitriangularGroup (Fin n) R,
            A = T * L * U
  | 0, A => by
    refine ⟨1, one_mem _, 1, one_mem _, 1, one_mem _, Subsingleton.elim _ _⟩
  | n + 1, A => by
    have hAinv : (∑ m : Fin (n + 1),
        (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) m *
          ((A⁻¹ : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) m (Fin.last n)) =
        1 := by
      have hmul := congrArg
        (fun g : GL (Fin (n + 1)) R ↦ (g : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
          (Fin.last n) (Fin.last n)) (mul_inv_cancel A)
      simpa only [Units.val_mul, Units.val_one, Matrix.mul_apply, Matrix.one_apply_eq] using hmul
    rw [Fin.sum_univ_castSucc, add_comm] at hAinv
    let b : R := ∑ k : Fin n,
      (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) k.castSucc *
        ((A⁻¹ : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) k.castSucc
          (Fin.last n)
    have hsr : ((A⁻¹ : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
        (Fin.last n) (Fin.last n) *
        (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) (Fin.last n) + b = 1 := by
      simpa only [b, mul_comm] using hAinv
    obtain ⟨y, hy⟩ := Ring.HasStableRangeOne.exists_isUnit_add_mul hsr
    let c : Fin n → R := fun k ↦ y *
      ((A⁻¹ : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) k.castSucc (Fin.last n)
    let hU₁M := one_add_sum_single_castSucc_last_isUpperUnitriangular c
    let U₁ : GL (Fin (n + 1)) R := hU₁M.toGL
    have hU₁ : U₁ ∈ TauCeti.upperUnitriangularGroup (Fin (n + 1)) R :=
      TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hU₁M
    let A₁ : GL (Fin (n + 1)) R := A * U₁
    have hA₁_last_unit : IsUnit ((A₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
        (Fin.last n) (Fin.last n)) := by
      have heq : (A₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) (Fin.last n) =
          (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) (Fin.last n) + y * b := by
        simp only [A₁, Units.val_mul, U₁, hU₁M.coe_toGL]
        rw [mul_one_add_sum_single_castSucc_last_apply_last]
        simp only [b, c, Finset.mul_sum, mul_left_comm]
      rwa [heq]
    obtain ⟨u, hu⟩ := hA₁_last_unit
    let d : Fin n → R := fun i ↦
      -((A₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.castSucc (Fin.last n) * (u⁻¹ : Rˣ))
    let hT₁M := one_add_sum_single_castSucc_last_isUpperUnitriangular d
    let T₁ : GL (Fin (n + 1)) R := hT₁M.toGL
    have hT₁ : T₁ ∈ TauCeti.upperUnitriangularGroup (Fin (n + 1)) R :=
      TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hT₁M
    let B : GL (Fin (n + 1)) R := T₁ * A₁
    have hB_col_last : ∀ i : Fin n,
        (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.castSucc (Fin.last n) = 0 := by
      intro i
      simp only [B, Units.val_mul, T₁, hT₁M.coe_toGL]
      rw [one_add_sum_single_castSucc_last_mul_apply_last,
        dite_eq_right (Fin.castSucc_lt_last i).ne, Fin.castPred_castSucc]
      simp only [d, ← hu]
      calc (A₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.castSucc (Fin.last n) +
            -((A₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.castSucc (Fin.last n) *
                ((u⁻¹ : Rˣ) : R)) * (u : R)
          = (A₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.castSucc (Fin.last n) -
              (A₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.castSucc (Fin.last n) *
                (((u⁻¹ : Rˣ) : R) * (u : R)) := by ring
        _ = 0 := by simp [Units.inv_mul]
    have hB_last_last :
        (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) (Fin.last n) = (u : R) := by
      simp only [B, Units.val_mul, T₁, hT₁M.coe_toGL]
      rw [one_add_sum_single_castSucc_last_mul_apply_last, dite_eq_left rfl, add_zero, hu]
    let B₀ : Matrix (Fin n) (Fin n) R :=
      (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R).submatrix Fin.castSucc Fin.castSucc
    have hB₀_det : IsUnit B₀.det := by
      let p : Fin (n + 1) → Prop := fun i ↦ i ≠ Fin.last n
      have hp : ∀ i, p i → ∀ j, ¬ p j →
          (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i j = 0 := by
        intro i hi j hj
        obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi
        obtain rfl : j = Fin.last n := not_not.mp hj
        exact hB_col_last i'
      have hdet := Matrix.twoBlockTriangular_det' (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) p hp
      let eSub : Fin n ≃ {i : Fin (n + 1) // p i} :=
        { toFun := fun i ↦ ⟨i.castSucc, (Fin.castSucc_lt_last i).ne⟩
          invFun := fun i ↦ Fin.castPred i.val i.property
          left_inv := fun _ ↦ Fin.castPred_castSucc
          right_inv := fun i ↦ Subtype.ext (Fin.castSucc_castPred i.val i.property) }
      have hsub : ((B : Matrix (Fin (n + 1)) (Fin (n + 1)) R).toBlock p p).det =
          B₀.det := by
        rw [← Matrix.det_reindex_self eSub.symm]
        rfl
      let _ : Unique {i : Fin (n + 1) // ¬ p i} :=
        ⟨⟨⟨Fin.last n, not_not.mpr rfl⟩⟩, fun i ↦ Subtype.ext (not_not.mp i.property)⟩
      have hlast : ((B : Matrix (Fin (n + 1)) (Fin (n + 1)) R).toBlock (¬ p ·) (¬ p ·)).det =
          (u : R) := by
        rw [Matrix.det_unique]
        exact hB_last_last
      rw [hsub, hlast] at hdet
      have hBunit : IsUnit (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R).det := B.det.isUnit
      rw [hdet] at hBunit
      exact isUnit_of_mul_isUnit_left hBunit
    let B₀GL : GL (Fin n) R := Matrix.GeneralLinearGroup.mk'' B₀ hB₀_det
    obtain ⟨T₀, hT₀, L₀, hL₀, U₀, hU₀, hB₀_eq⟩ :=
      exists_upperTri_mul_lowerUnitri_mul_upperUnitri_of_hasStableRangeOne n B₀GL
    let rowLast : Fin n → R := fun j ↦
      (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) j.castSucc
    let w : Fin n → R := ((u⁻¹ : Rˣ) : R) • (rowLast ᵥ*
      ((U₀⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R))
    let T₂ : GL (Fin (n + 1)) R :=
      TauCeti.glBlockSucc R n T₀ * Matrix.GeneralLinearGroup.diagonal (Fin.snoc (fun _ ↦ 1) u)
    let U₂ : GL (Fin (n + 1)) R := TauCeti.glBlockSucc R n U₀
    let L₂M : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
      Matrix.blockSucc (L₀ : Matrix (Fin n) (Fin n) R) +
        ∑ j : Fin n, Matrix.single (Fin.last n) j.castSucc (w j)
    have hL₂M : L₂M.IsLowerUnitriangular := by
      refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · induction i using Fin.lastCases with
        | last => exact absurd hij (not_lt_of_ge (Fin.le_last j))
        | cast i =>
          simp only [L₂M, Matrix.add_apply, Matrix.sum_apply]
          have hblk : Matrix.blockSucc (L₀ : Matrix (Fin n) (Fin n) R) i.castSucc j = 0 := by
            induction j using Fin.lastCases with
            | last => simp
            | cast j =>
              rw [Matrix.blockSucc_castSucc_castSucc]
              exact (LowerUnitriangularGroup.mem_iff.mp hL₀).1
                (Fin.castSucc_lt_castSucc_iff.mp hij)
          rw [hblk, zero_add]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          exact Matrix.single_apply_of_ne _ _ _ _ _ fun ⟨hik, _⟩ ↦
            (Fin.castSucc_lt_last i).ne hik.symm
      · induction i using Fin.lastCases with
        | last =>
          simp only [L₂M, Matrix.add_apply, Matrix.blockSucc_last_last, Matrix.sum_apply]
          rw [Finset.sum_eq_zero, add_zero]
          intro k _
          exact Matrix.single_apply_of_ne _ _ _ _ _ fun ⟨_, hkl⟩ ↦
            (Fin.castSucc_lt_last k).ne hkl
        | cast i =>
          simp only [L₂M, Matrix.add_apply, Matrix.blockSucc_castSucc_castSucc, Matrix.sum_apply]
          rw [(LowerUnitriangularGroup.mem_iff.mp hL₀).2 i, Finset.sum_eq_zero, add_zero]
          intro k _
          exact Matrix.single_apply_of_ne _ _ _ _ _ fun ⟨hik, _⟩ ↦
            (Fin.castSucc_lt_last i).ne hik.symm
    let L₂ : GL (Fin (n + 1)) R := hL₂M.toGL
    have hL₂ : L₂ ∈ lowerUnitriangularGroup (Fin (n + 1)) R :=
      LowerUnitriangularGroup.toGL_mem_lowerUnitriangularGroup hL₂M
    have hT₂ : T₂ ∈ TauCeti.upperTriangularGroup (Fin (n + 1)) R := by
      refine (TauCeti.upperTriangularGroup (Fin (n + 1)) R).mul_mem
        (glBlockSucc_mem_upperTriangularGroup hT₀) ?_
      rw [TauCeti.UpperTriangularGroup.mem_iff]
      intro i j hji
      have hji' : j < i := hji
      simp [hji'.ne']
    have hU₂ : U₂ ∈ TauCeti.upperUnitriangularGroup (Fin (n + 1)) R :=
      glBlockSucc_mem_upperUnitriangularGroup hU₀
    have hB_eq : B = T₂ * L₂ * U₂ := by
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      have hT₂_cs_cs (a b : Fin n) :
          (T₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) R) a.castSucc b.castSucc =
            (T₀ : Matrix (Fin n) (Fin n) R) a b := by
        simp [T₂, Units.val_mul]
      have hT₂_cs_last (a : Fin n) :
          (T₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) R) a.castSucc (Fin.last n) = 0 := by
        simp [T₂, Units.val_mul]
      have hT₂_last_cs (b : Fin n) :
          (T₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) b.castSucc = 0 := by
        simp [T₂, Units.val_mul]
      have hT₂_last_last :
          (T₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) (Fin.last n) = (u : R) := by
        simp [T₂, Units.val_mul]
      have hL₂_cs_cs (a b : Fin n) :
          (L₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) R) a.castSucc b.castSucc =
            (L₀ : Matrix (Fin n) (Fin n) R) a b := by
        simp only [L₂, hL₂M.coe_toGL, L₂M, Matrix.add_apply, Matrix.blockSucc_castSucc_castSucc,
          Matrix.sum_apply]
        rw [Finset.sum_eq_zero, add_zero]
        intro k _
        exact Matrix.single_apply_of_ne _ _ _ _ _ fun ⟨h1, _⟩ ↦
          (Fin.castSucc_lt_last a).ne h1.symm
      have hL₂_cs_last (a : Fin n) :
          (L₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) R) a.castSucc (Fin.last n) = 0 := by
        simp only [L₂, hL₂M.coe_toGL, L₂M, Matrix.add_apply, Matrix.blockSucc_castSucc_last,
          Matrix.sum_apply, zero_add]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        exact Matrix.single_apply_of_ne _ _ _ _ _ fun ⟨h1, _⟩ ↦
          (Fin.castSucc_lt_last a).ne h1.symm
      have hL₂_last_cs (b : Fin n) :
          (L₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) b.castSucc = w b := by
        simp only [L₂, hL₂M.coe_toGL, L₂M, Matrix.add_apply, Matrix.blockSucc_last_castSucc,
          Matrix.sum_apply, zero_add]
        rw [Finset.sum_eq_single b]
        · simp
        · intro k _ hkb
          exact Matrix.single_apply_of_ne _ _ _ _ _ fun ⟨_, h2⟩ ↦
            hkb (Fin.castSucc_inj.mp h2)
        · intro hb
          exact absurd (Finset.mem_univ b) hb
      have hL₂_last_last :
          (L₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) (Fin.last n) = 1 :=
        (LowerUnitriangularGroup.mem_iff.mp hL₂).2 (Fin.last n)
      have hU₂_cs_cs (a b : Fin n) :
          (U₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) R) a.castSucc b.castSucc =
            (U₀ : Matrix (Fin n) (Fin n) R) a b := by
        simp [U₂]
      have hU₂_cs_last (a : Fin n) :
          (U₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) R) a.castSucc (Fin.last n) = 0 := by
        simp [U₂]
      have hU₂_last_cs (b : Fin n) :
          (U₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) b.castSucc = 0 := by
        simp [U₂]
      have hU₂_last_last :
          (U₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) (Fin.last n) = 1 := by
        simp [U₂]
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last =>
          rw [hB_last_last]
          simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc, hU₂_cs_last,
            mul_zero, Finset.sum_const_zero, zero_add, hU₂_last_last, mul_one, hT₂_last_cs,
            zero_mul, hT₂_last_last, hL₂_last_last]
        | cast j =>
          have hrow : (u : R) * (w ᵥ* (U₀ : Matrix (Fin n) (Fin n) R)) j = rowLast j := by
            have hw : w ᵥ* (U₀ : Matrix (Fin n) (Fin n) R) =
                ((u⁻¹ : Rˣ) : R) • rowLast := by
              dsimp only [w]
              rw [Matrix.smul_vecMul, Matrix.vecMul_vecMul, ← Units.val_mul,
                inv_mul_cancel, Units.val_one, Matrix.vecMul_one]
            rw [hw, Pi.smul_apply, smul_eq_mul, ← mul_assoc, Units.mul_inv, one_mul]
          calc (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) j.castSucc
              = rowLast j := rfl
            _ = (u : R) * (w ᵥ* (U₀ : Matrix (Fin n) (Fin n) R)) j := hrow.symm
            _ = ((T₂ * L₂ * U₂ : GL (Fin (n + 1)) R) :
                  Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) j.castSucc := by
              simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc, hU₂_last_cs,
                mul_zero, add_zero, hT₂_last_cs, zero_mul, Finset.sum_const_zero, zero_add,
                hT₂_last_last, hL₂_last_cs, hU₂_cs_cs, Matrix.vecMul, dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          rw [hB_col_last i]
          simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc, hU₂_cs_last,
            mul_zero, Finset.sum_const_zero, zero_add, hU₂_last_last, mul_one, hL₂_cs_last,
            hT₂_cs_last, zero_mul]
        | cast j =>
          have hij := congrArg
            (fun g : GL (Fin n) R ↦ (g : Matrix (Fin n) (Fin n) R) i j) hB₀_eq
          have hB₀ij : (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.castSucc j.castSucc =
              B₀GL i j := by
            simp [B₀GL, B₀]
          rw [hB₀ij, hij]
          simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc, hU₂_last_cs,
            mul_zero, add_zero, hL₂_cs_last, hT₂_cs_last, zero_mul, hT₂_cs_cs, hL₂_cs_cs,
            hU₂_cs_cs]
    refine ⟨T₁⁻¹ * T₂,
      (TauCeti.upperTriangularGroup (Fin (n + 1)) R).mul_mem
        ((TauCeti.upperTriangularGroup (Fin (n + 1)) R).inv_mem
          (TauCeti.UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup hT₁)) hT₂,
      L₂, hL₂, U₂ * U₁⁻¹,
      (TauCeti.upperUnitriangularGroup (Fin (n + 1)) R).mul_mem hU₂
        ((TauCeti.upperUnitriangularGroup (Fin (n + 1)) R).inv_mem hU₁), ?_⟩
    calc A = T₁⁻¹ * (T₁ * (A * U₁)) * U₁⁻¹ := by group
      _ = T₁⁻¹ * B * U₁⁻¹ := by rfl
      _ = T₁⁻¹ * (T₂ * L₂ * U₂) * U₁⁻¹ := by rw [hB_eq]
      _ = T₁⁻¹ * T₂ * L₂ * (U₂ * U₁⁻¹) := by group

/-- **Vaserstein–Wheland three-factor decomposition (dual form)** (`\mathrm{LT} \cdot
\mathrm{U}^{\mathrm{up}} \cdot \mathrm{U}^{\mathrm{lw}}`): over any commutative ring $R$ of Bass
stable range one, every invertible $n \times n$ matrix $A \in \mathrm{GL}_n(R)$ factors as
$A = T U L$ with $T \in \mathrm{LT}_n(R)$ invertible lower triangular,
$U \in \mathrm{U}_n^{\mathrm{up}}(R)$ upper unitriangular, and $L \in \mathrm{U}_n^{\mathrm{lw}}(R)$
lower unitriangular. -/
theorem exists_lowerTri_mul_upperUnitri_mul_lowerUnitri_of_hasStableRangeOne
    {R : Type u} [CommRing R] [Ring.HasStableRangeOne R] (n : ℕ) (A : GL (Fin n) R) :
    ∃ T ∈ lowerTriangularGroup (Fin n) R,
      ∃ U ∈ TauCeti.upperUnitriangularGroup (Fin n) R,
        ∃ L ∈ lowerUnitriangularGroup (Fin n) R,
          A = T * U * L := by
  obtain ⟨T', hT', L', hL', U', hU', hEq⟩ :=
    exists_upperTri_mul_lowerUnitri_mul_upperUnitri_of_hasStableRangeOne n
      (Matrix.GeneralLinearGroup.inverseTranspose A)
  refine ⟨Matrix.GeneralLinearGroup.inverseTranspose T', ?_,
    Matrix.GeneralLinearGroup.inverseTranspose L', ?_,
    Matrix.GeneralLinearGroup.inverseTranspose U', ?_, ?_⟩
  · rwa [mem_lowerTriangularGroup_iff_inverseTranspose_mem,
      Matrix.GeneralLinearGroup.inverseTranspose_inverseTranspose]
  · rwa [← mem_lowerUnitriangularGroup_iff_inverseTranspose_mem]
  · rw [mem_lowerUnitriangularGroup_iff_inverseTranspose_mem,
      Matrix.GeneralLinearGroup.inverseTranspose_inverseTranspose]
    exact hU'
  · have hA := congrArg Matrix.GeneralLinearGroup.inverseTranspose hEq
    simpa only [Matrix.GeneralLinearGroup.inverseTranspose_inverseTranspose, map_mul] using hA

end VasersteinWheland

end Matrix
