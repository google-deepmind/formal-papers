module

public import PaperLib.LinearAlgebra.Determinant.Cauchy
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Cauchy Matrices and Cauchy's Determinant Formula

This module develops generalized Cauchy matrices, Cauchy's determinant formula, and full-rank
standard-basis augmentations of rectangular difference-denominator Cauchy matrices. All proofs use
only standard Lean axioms:

1. **Generalized Cauchy matrices and structural symmetries** (`PaperLib.Matrix.cauchy`,
   `PaperLib.Matrix.cauchy_transpose`, `PaperLib.Matrix.cauchy_submatrix`,
   `PaperLib.Matrix.cauchy_map`, `PaperLib.Matrix.cauchy_isSymm`,
   `PaperLib.Matrix.cauchy_isHermitian`, `PaperLib.Matrix.cauchy_eq_cauchyMatrix`):
   arbitrary index types `m, n` and carriers `[Add R] [Inv R]` with entries `(x i + y j)⁻¹`,
   together with the bridge to `Matrix.cauchyMatrix` on `Fin n`.
2. **Cauchy's determinant formula and ordered positivity** (`PaperLib.Matrix.det_cauchy`,
   `PaperLib.Matrix.det_cauchy_self`, `PaperLib.Matrix.det_cauchy_ne_zero`,
   `PaperLib.Matrix.isUnit_cauchy`, `PaperLib.Matrix.det_cauchy_pos`):
   closed-form determinant factorization via `Matrix.det_cauchyMatrix`, invertibility for injective
   node families, and strict determinant positivity over strictly ordered fields.
3. **Rectangular difference-denominator Cauchy matrices and standard-basis augmentations**
   (`PaperLib.Matrix.cauchyRectMatrix`, `PaperLib.Matrix.cauchyRectMatrix_def`,
   `PaperLib.Matrix.cauchyRectMatrix_apply`, `PaperLib.Matrix.cauchyRectMatrix_submatrix`,
   `PaperLib.Matrix.cauchyRectMatrix_eq_cauchy`,
   `PaperLib.Matrix.linearIndependent_cauchyRectMatrix_union_single`,
   `PaperLib.Matrix.rank_cauchyRectMatrix_union_single`):
   `m × n` matrices with `(i, j)`-entry `(x i - y j)⁻¹`, their identification with
   `cauchy x (-y)`, linear independence of any `A.card` Cauchy rows paired with `n - A.card`
   standard basis vectors (via nonsingularity of the complementary square Cauchy submatrix), and
   full row rank `n` for the stacked matrix.
4. **Concrete rational witnesses**: explicit `ℚ` determinant/unit evaluations for `2 × 2` Cauchy
   matrices and a `3 × 3` full-rank augmented Cauchy witness.

## Main definitions

* `PaperLib.Matrix.cauchy`: generalized Cauchy matrix with `(i, j)` entry `(x i + y j)⁻¹`.
* `PaperLib.Matrix.cauchyRectMatrix`: `m × n` rectangular difference-denominator Cauchy matrix with
  `(i, j)` entry `(x i - y j)⁻¹`.

## Main results

* `PaperLib.Matrix.cauchy_apply`, `PaperLib.Matrix.cauchy_apply_eq_one_div`
* `PaperLib.Matrix.cauchy_transpose`, `PaperLib.Matrix.cauchy_submatrix`,
  `PaperLib.Matrix.cauchy_map`, `PaperLib.Matrix.cauchy_isSymm`,
  `PaperLib.Matrix.cauchy_isHermitian`
* `PaperLib.Matrix.cauchy_eq_cauchyMatrix`, `PaperLib.Matrix.det_cauchy`,
  `PaperLib.Matrix.det_cauchy_self`, `PaperLib.Matrix.det_cauchy_ne_zero`,
  `PaperLib.Matrix.isUnit_cauchy`, `PaperLib.Matrix.det_cauchy_pos`
* `PaperLib.Matrix.cauchyRectMatrix_def`, `PaperLib.Matrix.cauchyRectMatrix_apply`,
  `PaperLib.Matrix.cauchyRectMatrix_submatrix`, `PaperLib.Matrix.cauchyRectMatrix_eq_cauchy`,
  `PaperLib.Matrix.linearIndependent_cauchyRectMatrix_union_single`,
  `PaperLib.Matrix.rank_cauchyRectMatrix_union_single`

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 2013,
  doi:10.1017/cbo9781139020411, ISBN 978-0-521-54823-6.
* R. Bhatia, *Positive Definite Matrices*, Princeton University Press, 2007,
  doi:10.1515/9781400827787.
* M. Fiedler, *Notes on Hilbert and Cauchy matrices*, Linear Algebra and its Applications, 2009,
  doi:10.1016/j.laa.2009.08.014.
* G. Heinig, *Inversion of Generalized Cauchy Matrices and other Classes of Structured Matrices*,
  in *Linear Algebra for Signal Processing*, Springer, 1995, doi:10.1007/978-1-4612-4228-4_5.
* R. M. Roth and A. Lempel, *On MDS codes via Cauchy matrices*, IEEE Transactions on Information
  Theory, 1989, doi:10.1109/18.45291.
* Augusto Ferrante, *On the Positivity of a Class of Cauchy-Like Matrices*, arXiv:2606.11100
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Definition and structural properties -/

section Basic

variable {m n m' n' R S : Type*}

/-- The Cauchy matrix associated with node families `x : m → R` and `y : n → R`, whose `(i, j)`
entry is `(x i + y j)⁻¹`. -/
@[expose]
def cauchy [Add R] [Inv R] (x : m → R) (y : n → R) : _root_.Matrix m n R :=
  _root_.Matrix.of fun i j ↦ (x i + y j)⁻¹

/-- Entrywise evaluation of `PaperLib.Matrix.cauchy`. -/
@[simp, grind =]
theorem cauchy_apply [Add R] [Inv R] (x : m → R) (y : n → R) (i : m) (j : n) :
    cauchy x y i j = (x i + y j)⁻¹ :=
  rfl

/-- Over a division semiring, `PaperLib.Matrix.cauchy x y i j` equals `1 / (x i + y j)`. -/
theorem cauchy_apply_eq_one_div [DivisionSemiring R] (x : m → R) (y : n → R) (i : m) (j : n) :
    cauchy x y i j = 1 / (x i + y j) :=
  (one_div _).symm

/-- Transposing a Cauchy matrix swaps its two node families. -/
@[simp, grind =]
theorem cauchy_transpose [AddCommMagma R] [Inv R] (x : m → R) (y : n → R) :
    (cauchy x y)ᵀ = cauchy y x := by
  ext i j
  simp [add_comm]

/-- Submatrix restriction of a Cauchy matrix composes the node families. -/
@[simp, grind =]
theorem cauchy_submatrix [Add R] [Inv R] (x : m → R) (y : n → R) (f : m' → m) (g : n' → n) :
    (cauchy x y).submatrix f g = cauchy (x ∘ f) (y ∘ g) :=
  rfl

/-- Mapping a Cauchy matrix along a division-ring homomorphism maps its node families. -/
theorem cauchy_map [DivisionRing R] [DivisionRing S] (φ : R →+* S) (x : m → R) (y : n → R) :
    (cauchy x y).map φ = cauchy (φ ∘ x) (φ ∘ y) := by
  ext i j
  simp

/-- A symmetric Cauchy matrix `PaperLib.Matrix.cauchy x x` is symmetric. -/
theorem cauchy_isSymm [AddCommMagma R] [Inv R] (x : n → R) : (cauchy x x).IsSymm := by
  ext i j
  simp [add_comm]

/-- Over a commutative star-monoid with trivial star, `PaperLib.Matrix.cauchy x x` is
Hermitian. -/
theorem cauchy_isHermitian [AddCommMonoid R] [Inv R] [Star R] [TrivialStar R] (x : n → R) :
    (cauchy x x).IsHermitian := by
  ext i j
  simp [add_comm]

/-- On `Fin n → K` over a field `K`, `PaperLib.Matrix.cauchy x y` coincides with
`Matrix.cauchyMatrix x y`. -/
theorem cauchy_eq_cauchyMatrix {n : ℕ} {K : Type*} [Field K] (x y : Fin n → K) :
    cauchy x y = cauchyMatrix x y :=
  rfl

end Basic

/-! ### 2. Cauchy's determinant formula and ordered positivity -/

section Determinant

/-- **Cauchy's determinant formula**: over any field `K`, if `x, y : Fin n → K` satisfy
`x i + y j ≠ 0` for all `i, j`, then
`det (cauchy x y) = (∏ i < j, (x j - x i) * (y j - y i)) / ∏ i j, (x i + y j)`. -/
theorem det_cauchy {n : ℕ} {K : Type*} [Field K] (x y : Fin n → K)
    (hxy : ∀ i j : Fin n, x i + y j ≠ 0) :
    (cauchy x y).det =
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          (x j - x i) * (y j - y i)) /
        (∏ i : Fin n, ∏ j : Fin n, (x i + y j)) := by
  rw [cauchy_eq_cauchyMatrix, det_cauchyMatrix hxy]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext j
  simp [Finset.mem_Ioi]

/-- **Symmetric Cauchy determinant formula**: over any field `K`, if `x i + x j ≠ 0` for all
`i, j`, then `det (cauchy x x) = (∏ i < j, (x j - x i) ^ 2) / ∏ i j, (x i + x j)`. -/
theorem det_cauchy_self {n : ℕ} {K : Type*} [Field K] (x : Fin n → K)
    (hx : ∀ i j : Fin n, x i + x j ≠ 0) :
    (cauchy x x).det =
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), (x j - x i) ^ 2) /
        (∏ i : Fin n, ∏ j : Fin n, (x i + x j)) := by
  rw [det_cauchy x x hx]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by ring

/-- Over any field, a square Cauchy matrix `cauchy x y` with `x i + y j ≠ 0` and injective node
families `x` and `y` has nonzero determinant. -/
theorem det_cauchy_ne_zero {n : ℕ} {K : Type*} [Field K] {x y : Fin n → K}
    (hxy : ∀ i j : Fin n, x i + y j ≠ 0) (hx : Function.Injective x)
    (hy : Function.Injective y) :
    (cauchy x y).det ≠ 0 := by
  rw [cauchy_eq_cauchyMatrix]
  exact det_cauchyMatrix_ne_zero hxy hx hy

/-- Over any field, a square Cauchy matrix `cauchy x y` with `x i + y j ≠ 0` and injective node
families `x` and `y` is a unit in `Matrix (Fin n) (Fin n) K`. -/
theorem isUnit_cauchy {n : ℕ} {K : Type*} [Field K] {x y : Fin n → K}
    (hxy : ∀ i j : Fin n, x i + y j ≠ 0) (hx : Function.Injective x)
    (hy : Function.Injective y) :
    IsUnit (cauchy x y) := by
  rw [cauchy_eq_cauchyMatrix]
  exact (isUnit_cauchyMatrix_iff hxy).mpr ⟨hx, hy⟩

/-- Over any strictly linearly ordered field, a symmetric square Cauchy matrix `cauchy x x` with
strictly positive, pairwise distinct nodes has strictly positive determinant. -/
theorem det_cauchy_pos {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {x : Fin n → K} (hpos : ∀ i : Fin n, 0 < x i) (hx : Function.Injective x) :
    0 < (cauchy x x).det := by
  have hne : ∀ i j : Fin n, x i + x j ≠ 0 := fun i j ↦ (add_pos (hpos i) (hpos j)).ne'
  rw [det_cauchy_self x hne]
  refine div_pos ?_ ?_
  · refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_filter.mp hj).2.ne
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr fun h ↦ hij (hx h).symm)
  · exact Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ add_pos (hpos i) (hpos j)

end Determinant

/-! ### 3. Rectangular Cauchy matrices and standard-basis augmentations -/

section RectangularCauchy

variable {K : Type*} [Field K]

/-- The `m × n` rectangular difference-denominator Cauchy matrix associated with node vectors
`x : Fin m → K` and `y : Fin n → K`, whose `(i, j)`-entry is `(x i - y j)⁻¹`. -/
def cauchyRectMatrix {m n : ℕ} (x : Fin m → K) (y : Fin n → K) :
    _root_.Matrix (Fin m) (Fin n) K :=
  _root_.Matrix.of fun i j ↦ (x i - y j)⁻¹

/-- Definitional unfolding of `PaperLib.Matrix.cauchyRectMatrix`. -/
theorem cauchyRectMatrix_def {m n : ℕ} (x : Fin m → K) (y : Fin n → K) :
    cauchyRectMatrix x y = _root_.Matrix.of fun i j ↦ (x i - y j)⁻¹ := by
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.cauchyRectMatrix`. -/
@[simp, grind =]
theorem cauchyRectMatrix_apply {m n : ℕ} (x : Fin m → K) (y : Fin n → K) (i : Fin m)
    (j : Fin n) :
    cauchyRectMatrix x y i j = (x i - y j)⁻¹ := by
  rfl

/-- Reindexing rows and columns of `PaperLib.Matrix.cauchyRectMatrix` composes with the node
maps. -/
theorem cauchyRectMatrix_submatrix {m n m' n' : ℕ} (x : Fin m → K) (y : Fin n → K)
    (f : Fin m' → Fin m) (g : Fin n' → Fin n) :
    (cauchyRectMatrix x y).submatrix f g = cauchyRectMatrix (x ∘ f) (y ∘ g) := by
  rfl

/-- Over a field `K`, the rectangular difference-denominator Cauchy matrix `cauchyRectMatrix x y`
coincides with `cauchy x (-y)`. -/
theorem cauchyRectMatrix_eq_cauchy {m n : ℕ} (x : Fin m → K) (y : Fin n → K) :
    cauchyRectMatrix x y = cauchy x (-y) := by
  ext i j
  simp [sub_eq_add_neg]

/-- Given injective node vectors `x : Fin m → K` and `y : Fin n → K` with `∀ i j, x i - y j ≠ 0`,
and index sets `A : Finset (Fin m)` and `J : Finset (Fin n)` with `A.card + J.card = n`, the
rows of `cauchyRectMatrix x y` indexed by `A` together with the standard basis vectors indexed by
`J` form a `K`-linearly independent family in `Fin n → K`. -/
theorem linearIndependent_cauchyRectMatrix_union_single {m n : ℕ} {x : Fin m → K}
    {y : Fin n → K} (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j, x i - y j ≠ 0) {A : Finset (Fin m)} {J : Finset (Fin n)}
    (hcard : A.card + J.card = n) :
    LinearIndependent K
      (Sum.elim (fun i : A ↦ cauchyRectMatrix x y i.val)
        (fun j : J ↦ Pi.single j.val (1 : K))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let a : A → K := fun i ↦ g (Sum.inl i)
  let b : J → K := fun j ↦ g (Sum.inr j)
  have hsum :
      (∑ i : A, a i • cauchyRectMatrix x y i.val) +
        (∑ j : J, b j • Pi.single j.val (1 : K)) = 0 := by
    simpa [a, b, Fintype.sum_sum_type] using hg
  let d : ℕ := A.card
  let Jc : Finset (Fin n) := Finset.univ \ J
  have hJc_card : Jc.card = d := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  let eA : Fin d ≃ A := (Finset.equivFin A).symm
  let eJ : Fin d ≃ Jc := (Finset.equivFinOfCardEq hJc_card).symm
  let xA : Fin d → K := fun r ↦ x (eA r).val
  let yJ : Fin d → K := fun s ↦ y (eJ s).val
  let M : _root_.Matrix (Fin d) (Fin d) K := cauchySubMatrix xA yJ
  have hxA : Function.Injective xA := hx.comp (Subtype.val_injective.comp eA.injective)
  have hyJ : Function.Injective yJ := hy.comp (Subtype.val_injective.comp eJ.injective)
  have hM_det : M.det ≠ 0 :=
    det_cauchySubMatrix_ne_zero (fun r s ↦ hxy (eA r).val (eJ s).val) hxA hyJ
  have hM_unit : IsUnit M :=
    (_root_.Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 hM_det)
  have hM_inj : Function.Injective M.vecMul :=
    _root_.Matrix.vecMul_injective_of_isUnit hM_unit
  have hvecMul : _root_.Matrix.vecMul (fun r ↦ a (eA r)) M = 0 := by
    ext s
    have hs_mem : (eJ s).val ∈ Jc := (eJ s).property
    have hs_not_J : (eJ s).val ∉ J := (Finset.mem_sdiff.1 hs_mem).2
    have hpt := congr_fun hsum (eJ s).val
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      cauchyRectMatrix_apply, Pi.zero_apply] at hpt
    have hb_zero :
        (∑ j : J, b j * (Pi.single j.val (1 : K) : Fin n → K) (eJ s).val) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : j.val ≠ (eJ s).val := fun heq ↦ hs_not_J (heq ▸ j.property)
      simp [hne]
    rw [hb_zero, add_zero] at hpt
    simpa [M, cauchySubMatrix_apply, xA, yJ, _root_.Matrix.vecMul, dotProduct] using
      (eA.sum_comp fun i : A ↦ a i * (x i.val - y (eJ s).val)⁻¹).trans hpt
  have ha_comp : (fun r ↦ a (eA r)) = 0 :=
    hM_inj (hvecMul.trans (_root_.Matrix.zero_vecMul M).symm)
  have ha : ∀ i : A, a i = 0 := fun i ↦ by
    have hi := congr_fun ha_comp (eA.symm i)
    simpa using hi
  have hsum_b : (∑ j : J, b j • Pi.single j.val (1 : K)) = 0 := by
    simpa [ha] using hsum
  have hb : ∀ j : J, b j = 0 := fun j₀ ↦ by
    have hpt := congr_fun hsum_b j₀.val
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hpt
    rw [Finset.sum_eq_single j₀] at hpt
    · simpa using hpt
    · intro j _ hj
      have hne : j.val ≠ j₀.val := fun heq ↦ hj (Subtype.ext heq)
      simp [hne]
    · simp
  intro z
  rcases z with i | j
  · exact ha i
  · exact hb j

/-- Stacking `r ≤ n` rows of `cauchyRectMatrix x y` (selected by an injective `f : Fin r → Fin m`)
with `n - r` standard basis rows (selected by an injective `g : Fin (n - r) → Fin n`) yields an
`n × n` matrix of full rank `n`. -/
theorem rank_cauchyRectMatrix_union_single {m n r : ℕ} {x : Fin m → K} {y : Fin n → K}
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i - y j ≠ 0)
    {f : Fin r → Fin m} {g : Fin (n - r) → Fin n} (hf : Function.Injective f)
    (hg : Function.Injective g) (hr : r ≤ n) :
    (_root_.Matrix.of
      (Sum.elim (fun i ↦ cauchyRectMatrix x y (f i))
        (fun k ↦ Pi.single (g k) (1 : K)))).rank = n := by
  classical
  let A : Finset (Fin m) := Finset.univ.image f
  let J : Finset (Fin n) := Finset.univ.image g
  have hA_card : A.card = r := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have hJ_card : J.card = n - r := by
    rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin]
  have hcard : A.card + J.card = n := by omega
  have hli_sub := linearIndependent_cauchyRectMatrix_union_single hx hy hxy hcard
  let φ : Fin r ⊕ Fin (n - r) → A ⊕ J :=
    Sum.elim
      (fun i ↦ Sum.inl ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
      (fun k ↦ Sum.inr ⟨g k, Finset.mem_image_of_mem g (Finset.mem_univ k)⟩)
  have hφ : Function.Injective φ := by
    rintro (i₁ | k₁) (i₂ | k₂) h
    · exact congrArg Sum.inl (hf (congrArg Subtype.val (Sum.inl.inj h)))
    · cases h
    · cases h
    · exact congrArg Sum.inr (hg (congrArg Subtype.val (Sum.inr.inj h)))
  let M : _root_.Matrix (Fin r ⊕ Fin (n - r)) (Fin n) K :=
    _root_.Matrix.of
      (Sum.elim (fun i ↦ cauchyRectMatrix x y (f i)) (fun k ↦ Pi.single (g k) (1 : K)))
  have hrow_eq :
      M.row =
        (Sum.elim (fun i : A ↦ cauchyRectMatrix x y i.val)
          (fun j : J ↦ Pi.single j.val (1 : K))) ∘ φ := by
    ext (i | k) j <;> rfl
  have hli : LinearIndependent K M.row := by
    rw [hrow_eq]
    exact hli_sub.comp φ hφ
  rw [hli.rank_matrix, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

/-- Concrete non-vacuity witness for `PaperLib.Matrix.rank_cauchyRectMatrix_union_single` over `ℚ`:
stacking the first `2` rows of the `3 × 3` Cauchy matrix for `x = ![1, 2, 3]` and
`y = ![0, -1, -2]` with the standard basis row `Pi.single 1 1` produces a `3 × 3` matrix of full
rank `3`. -/
example :
    let x : Fin 3 → ℚ := fun i ↦ (i : ℚ) + 1
    let y : Fin 3 → ℚ := fun j ↦ -(j : ℚ)
    let f : Fin 2 → Fin 3 := Fin.castSucc
    let g : Fin (3 - 2) → Fin 3 := fun _ ↦ 1
    (_root_.Matrix.of
      (Sum.elim (fun i ↦ cauchyRectMatrix x y (f i))
        (fun k ↦ Pi.single (g k) (1 : ℚ)))).rank = 3 := by
  dsimp only
  refine rank_cauchyRectMatrix_union_single (m := 3) (n := 3) (r := 2)
    (x := fun i : Fin 3 ↦ (i : ℚ) + 1) (y := fun j : Fin 3 ↦ -(j : ℚ))
    (fun i j h ↦ Fin.ext (by exact_mod_cast (by linarith : (i : ℚ) = (j : ℚ))))
    (fun i j h ↦ Fin.ext (by exact_mod_cast (by linarith : (i : ℚ) = (j : ℚ))))
    (fun i j ↦ by rw [sub_neg_eq_add]; positivity)
    (Fin.castSucc_injective (n := 2))
    (fun a b _ ↦ Fin.ext (by omega))
    (by decide)

end RectangularCauchy

/-! ### 4. Concrete rational determinant witnesses -/

section Witnesses

example :
    (cauchy ![(1 : ℚ), 2] ![3, 4]).det = 1 / 600 ∧
      IsUnit (cauchy ![(1 : ℚ), 2] ![3, 4]) ∧
      (cauchy ![(1 : ℚ), 2] ![1, 2]).det = 1 / 72 := by
  have hxy : ∀ i j : Fin 2, ![(1 : ℚ), 2] i + ![(3 : ℚ), 4] j ≠ 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num
  have h1 : (cauchy ![(1 : ℚ), 2] ![3, 4]).det = 1 / 600 := by
    rw [cauchy_eq_cauchyMatrix, det_cauchyMatrix_fin_two hxy]
    norm_num
  have h2 : IsUnit (cauchy ![(1 : ℚ), 2] ![3, 4]) := by
    rw [isUnit_iff_isUnit_det, h1]
    norm_num
  have hxx : ∀ i j : Fin 2, ![(1 : ℚ), 2] i + ![(1 : ℚ), 2] j ≠ 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num
  have h3 : (cauchy ![(1 : ℚ), 2] ![1, 2]).det = 1 / 72 := by
    rw [cauchy_eq_cauchyMatrix, det_cauchyMatrix_fin_two hxx]
    norm_num
  exact ⟨h1, h2, h3⟩

end Witnesses

end PaperLib.Matrix
