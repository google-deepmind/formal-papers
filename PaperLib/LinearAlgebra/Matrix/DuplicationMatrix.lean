module

public import PaperLib.LinearAlgebra.Matrix.Kronecker

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Half-Vectorization and the Magnus–Neudecker Duplication Matrix

This module develops standard unscaled half-vectorization `Matrix.vech`, symmetric reconstruction
`Matrix.symmOfVech`, the Magnus–Neudecker duplication matrix `Matrix.duplicationMatrix`, and the
elimination matrix `Matrix.eliminationMatrix` over arbitrary semirings, rings, and fields on
general linearly ordered finite index types `ι` as well as `Fin n`.

## Main declarations

* `Matrix.HalfVecIdx`, `Matrix.card_halfVecIdx`, `Matrix.card_halfVecIdx_fin`: upper-triangular
  index pairs `{ p : ι × ι // p.1 ≤ p.2 }` and their cardinality `|ι| * (|ι| + 1) / 2`.
* `Matrix.vech`, `Matrix.vech_def`, `Matrix.vech_apply`, `Matrix.vech_zero`, `Matrix.vech_add`,
  `Matrix.vech_sub`, `Matrix.vech_neg`, `Matrix.vech_smul`, `Matrix.vech_sum`,
  `Matrix.vechLinearMap`: unscaled half-vectorization extracting entries `(i, j)` with `i ≤ j`.
* `Matrix.symmOfVech`, `Matrix.symmOfVech_def`, `Matrix.symmOfVech_apply_of_le`,
  `Matrix.symmOfVech_apply_of_gt`, `Matrix.isSymm_symmOfVech`, `Matrix.vech_symmOfVech`,
  `Matrix.symmOfVech_vech`, `Matrix.symmOfVech_injective`, `Matrix.symmOfVechLinearMap`,
  `Matrix.vechLinearEquiv`, `Matrix.finrank_symmMatrix`: symmetric reconstruction and the
  `R`-linear equivalence `{ A : Matrix ι ι R // A.IsSymm } ≃ₗ[R] (HalfVecIdx ι → R)`.
* `Matrix.duplicationMatrix`, `Matrix.duplicationMatrix_def`, `Matrix.duplicationMatrix_apply`,
  `Matrix.duplicationMatrix_mulVec_eq_vec_symmOfVech`, `Matrix.duplicationMatrix_mulVec_vech`,
  `Matrix.mulVec_duplicationMatrix_injective`, `Matrix.rank_duplicationMatrix`,
  `Matrix.rank_duplicationMatrix_fin`, `Matrix.vec_isSymm_iff_mem_range_duplicationMatrix`,
  `Matrix.vec_mem_range_mulVecLin_duplicationMatrix_iff`,
  `Matrix.mulVec_mul_duplicationMatrix_injective_iff`, `Matrix.rank_mul_duplicationMatrix_eq_iff`,
  `Matrix.rank_mul_duplicationMatrix_fin_eq_iff`,
  `Matrix.vecLinearEquiv_symm_duplicationMatrix_mulVec`,
  `Matrix.vecLinearEquiv_symm_duplicationMatrix_mulVec_vech`,
  `Matrix.kroneckerComm_mul_duplicationMatrix`,
  `Matrix.kronecker_self_mulVec_duplicationMatrix_mulVec_vech`,
  `Matrix.kroneckerSum_self_mulVec_duplicationMatrix_mulVec_vech`:
  the Magnus–Neudecker duplication matrix, injectivity, range characterization, field rank
  formulas, full-rank left-multiplication criterion, and bridges to `Matrix.vecLinearEquiv` and
  `Matrix.kroneckerComm`.
* `Matrix.eliminationMatrix`, `Matrix.eliminationMatrix_def`, `Matrix.eliminationMatrix_apply`,
  `Matrix.eliminationMatrix_mulVec_vec`, `Matrix.eliminationMatrix_mul_duplicationMatrix`:
  the Magnus–Neudecker elimination matrix as a characteristic-free left inverse to
  `Matrix.duplicationMatrix`.
* `Matrix.duplicationMatrix_fin_two_mulVec_vech_witness`,
  `Matrix.duplicationMatrix_fin_two_mem_range_witness`,
  `Matrix.not_mem_range_duplicationMatrix_fin_two_witness`,
  `Matrix.rank_duplicationMatrix_fin_two_witness`,
  `Matrix.exists_duplicationMatrix_fin_two_witnesses`,
  `Matrix.exists_rank_mul_duplicationMatrix_fin_two_witnesses`:
  concrete `Fin 2` positive reconstruction, non-symmetric sharpness, and rank witnesses.

## References

* Yuexin Cao, Yibei Li, Zhuo Zou, Xiaoming Hu, *Inverse Continuous-Time Linear Quadratic
  Regulator: From Control Cost Matrix to Entire Cost Reconstruction*, arXiv:2510.04083 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

open scoped Kronecker

/-! ### 1. Upper-triangular half-vectorization indices -/

/-- Upper-triangular index pairs `(i, j)` with `i ≤ j` on an ordered index type `ι`. -/
abbrev HalfVecIdx (ι : Type*) [LE ι] : Type _ := { p : ι × ι // p.1 ≤ p.2 }

/-- Cardinality of `Matrix.HalfVecIdx ι` for any finite linear order `ι` is
`Fintype.card ι * (Fintype.card ι + 1) / 2`. -/
theorem card_halfVecIdx (ι : Type*) [Fintype ι] [LinearOrder ι] :
    Fintype.card (HalfVecIdx ι) = Fintype.card ι * (Fintype.card ι + 1) / 2 := by
  let S_le : Finset (ι × ι) := Finset.univ.filter fun p : ι × ι ↦ p.1 ≤ p.2
  let S_lt : Finset (ι × ι) := Finset.univ.filter fun p : ι × ι ↦ p.1 < p.2
  let S_gt : Finset (ι × ι) := Finset.univ.filter fun p : ι × ι ↦ p.2 < p.1
  let S_eq : Finset (ι × ι) := Finset.univ.filter fun p : ι × ι ↦ p.1 = p.2
  have hcard_le : Fintype.card (HalfVecIdx ι) = S_le.card := Fintype.card_subtype _
  have hcompl : S_le.card + S_gt.card = Fintype.card ι * Fintype.card ι := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ι × ι)))
      (fun p : ι × ι ↦ p.1 ≤ p.2)
    have hnot : (Finset.univ.filter fun p : ι × ι ↦ ¬ p.1 ≤ p.2) = S_gt := by
      ext ⟨i, j⟩
      simp [S_gt, not_le]
    rw [hnot, Finset.card_univ, Fintype.card_prod] at h
    exact h
  have hpart : S_le = S_eq ∪ S_lt := by
    ext ⟨i, j⟩
    simp [S_le, S_eq, S_lt, le_iff_eq_or_lt]
  have hdisj : Disjoint S_eq S_lt := by
    rw [Finset.disjoint_filter]
    intro p _ heq hlt
    exact hlt.ne heq
  have hcard_eq : S_eq.card = Fintype.card ι := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun p _ ↦ p.1)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb hab ↦ by
        have ha' : a.1 = a.2 := (Finset.mem_filter.mp ha).2
        have hb' : b.1 = b.2 := (Finset.mem_filter.mp hb).2
        exact Prod.ext hab (ha'.symm.trans (hab.trans hb')))
      (fun i _ ↦ ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
  have hcard_lt_gt : S_lt.card = S_gt.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun q hq ↦ ⟨(q.2, q.1),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, rfl⟩)
  have hle_sum : S_le.card = Fintype.card ι + S_lt.card := by
    rw [hpart, Finset.card_union_of_disjoint hdisj, hcard_eq]
  have htwo : 2 * S_le.card = Fintype.card ι * (Fintype.card ι + 1) := by
    have h1 : S_le.card + S_le.card = Fintype.card ι + Fintype.card ι * Fintype.card ι := by
      calc S_le.card + S_le.card
        _ = (Fintype.card ι + S_lt.card) + S_le.card := by rw [hle_sum]
        _ = Fintype.card ι + (S_le.card + S_gt.card) := by rw [hcard_lt_gt]; ring
        _ = Fintype.card ι + Fintype.card ι * Fintype.card ι := by rw [hcompl]
    linarith [show Fintype.card ι * (Fintype.card ι + 1) =
      Fintype.card ι + Fintype.card ι * Fintype.card ι by ring]
  rw [hcard_le, ← htwo, Nat.mul_div_cancel_left _ zero_lt_two]

/-- Cardinality of `Matrix.HalfVecIdx (Fin n)` is `n * (n + 1) / 2`. -/
theorem card_halfVecIdx_fin (n : ℕ) : Fintype.card (HalfVecIdx (Fin n)) = n * (n + 1) / 2 := by
  rw [card_halfVecIdx, Fintype.card_fin]

/-! ### 2. Unscaled half-vectorization `Matrix.vech` -/

/-- Unscaled half-vectorization `Matrix.vech A` extracting the upper-triangular entries
`A u.1.1 u.1.2` (`u.1.1 ≤ u.1.2`) of a square matrix `A : Matrix ι ι R`. -/
def vech {R ι : Type*} [LE ι] (A : Matrix ι ι R) : HalfVecIdx ι → R :=
  fun u ↦ A u.val.1 u.val.2

section VechBasic

variable {R ι : Type*} [LE ι]

/-- Definitional expansion of `Matrix.vech`. -/
theorem vech_def (A : Matrix ι ι R) : A.vech = fun u ↦ A u.val.1 u.val.2 := rfl

/-- Evaluation of `A.vech` at `u : HalfVecIdx ι`. -/
@[simp, grind =]
theorem vech_apply (A : Matrix ι ι R) (u : HalfVecIdx ι) : A.vech u = A u.val.1 u.val.2 := rfl

/-- Half-vectorization commutes with entrywise mapping. -/
theorem vech_map {S : Type*} (A : Matrix ι ι R) (f : R → S) :
    (A.map f).vech = f ∘ A.vech := rfl

/-- Half-vectorization of the zero matrix is zero. -/
@[simp]
theorem vech_zero [Zero R] : (0 : Matrix ι ι R).vech = 0 := rfl

/-- Half-vectorization preserves addition. -/
@[simp]
theorem vech_add [Add R] (A B : Matrix ι ι R) : (A + B).vech = A.vech + B.vech := rfl

/-- Half-vectorization preserves subtraction. -/
@[simp]
theorem vech_sub [Sub R] (A B : Matrix ι ι R) : (A - B).vech = A.vech - B.vech := rfl

/-- Half-vectorization preserves negation. -/
@[simp]
theorem vech_neg [Neg R] (A : Matrix ι ι R) : (-A).vech = -A.vech := rfl

/-- Half-vectorization preserves scalar multiplication. -/
@[simp]
theorem vech_smul {S : Type*} [SMul S R] (c : S) (A : Matrix ι ι R) :
    (c • A).vech = c • A.vech := rfl

/-- Half-vectorization preserves finite sums. -/
@[simp]
theorem vech_sum {κ : Type*} [AddCommMonoid R] (s : Finset κ) (f : κ → Matrix ι ι R) :
    (∑ k ∈ s, f k).vech = ∑ k ∈ s, (f k).vech := by
  ext u
  simp [Matrix.sum_apply]

end VechBasic

/-- Bundled `R`-linear map `Matrix.vech` from `Matrix ι ι R` to `HalfVecIdx ι → R`. -/
def vechLinearMap (R ι : Type*) [Semiring R] [LE ι] :
    Matrix ι ι R →ₗ[R] (HalfVecIdx ι → R) where
  toFun := vech
  map_add' := vech_add
  map_smul' := vech_smul

section VechLinearMap

variable {R ι : Type*} [Semiring R] [LE ι]

/-- Definitional expansion of `Matrix.vechLinearMap`. -/
theorem vechLinearMap_def :
    vechLinearMap R ι = { toFun := vech, map_add' := vech_add, map_smul' := vech_smul } := rfl

/-- The underlying function of `Matrix.vechLinearMap R ι` is `Matrix.vech`. -/
theorem coe_vechLinearMap : ⇑(vechLinearMap R ι) = vech := rfl

/-- Evaluating `Matrix.vechLinearMap R ι` at `A` yields `A.vech`. -/
@[simp, grind =]
theorem vechLinearMap_apply (A : Matrix ι ι R) : vechLinearMap R ι A = A.vech := rfl

end VechLinearMap

/-! ### 3. Symmetric reconstruction `Matrix.symmOfVech` and `Matrix.vechLinearEquiv` -/

/-- Reconstruct a symmetric `ι × ι` matrix from a half-vector `v : HalfVecIdx ι → R` by copying
`v ⟨(i, j), _⟩` for `i ≤ j` and `v ⟨(j, i), _⟩` for `j < i`. -/
def symmOfVech {R ι : Type*} [LinearOrder ι] (v : HalfVecIdx ι → R) : Matrix ι ι R :=
  Matrix.of fun i j ↦ if h : i ≤ j then v ⟨(i, j), h⟩ else v ⟨(j, i), (le_of_not_ge h)⟩

section SymmOfVech

variable {R ι : Type*} [LinearOrder ι]

/-- Definitional expansion of `Matrix.symmOfVech`. -/
theorem symmOfVech_def (v : HalfVecIdx ι → R) :
    symmOfVech v =
      Matrix.of fun i j ↦ if h : i ≤ j then v ⟨(i, j), h⟩ else v ⟨(j, i), (le_of_not_ge h)⟩ :=
  rfl

/-- Upper-triangular entry formula (`i ≤ j`) for `Matrix.symmOfVech`. -/
@[simp, grind =]
theorem symmOfVech_apply_of_le (v : HalfVecIdx ι → R) {i j : ι} (h : i ≤ j) :
    symmOfVech v i j = v ⟨(i, j), h⟩ := by
  simp [symmOfVech, h]

/-- Strictly lower-triangular entry formula (`j < i`) for `Matrix.symmOfVech`. -/
@[simp, grind =]
theorem symmOfVech_apply_of_gt (v : HalfVecIdx ι → R) {i j : ι} (h : j < i) :
    symmOfVech v i j = v ⟨(j, i), h.le⟩ := by
  simp [symmOfVech, not_le.mpr h]

/-- Uniform `(min i j, max i j)` entry formula for `Matrix.symmOfVech`. -/
theorem symmOfVech_apply_min_max (v : HalfVecIdx ι → R) (i j : ι) :
    symmOfVech v i j = v ⟨(min i j, max i j), min_le_max⟩ := by
  rcases le_or_gt i j with hij | hji
  · simp [hij]
  · simp [hji, min_eq_right hji.le, max_eq_left hji.le]

/-- Every matrix constructed by `Matrix.symmOfVech` is symmetric. -/
theorem isSymm_symmOfVech (v : HalfVecIdx ι → R) : (symmOfVech v).IsSymm := by
  ext i j
  rw [transpose_apply]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [symmOfVech_apply_of_gt v hlt, symmOfVech_apply_of_le v hlt.le]
  · rfl
  · rw [symmOfVech_apply_of_le v hgt.le, symmOfVech_apply_of_gt v hgt]

/-- `Matrix.vech` is left-inverse to `Matrix.symmOfVech`. -/
@[simp, grind =]
theorem vech_symmOfVech (v : HalfVecIdx ι → R) : (symmOfVech v).vech = v := by
  ext ⟨⟨i, j⟩, hij⟩
  simp [hij]

/-- `Matrix.symmOfVech` is left-inverse to `Matrix.vech` on symmetric matrices. -/
theorem symmOfVech_vech {A : Matrix ι ι R} (hA : A.IsSymm) : symmOfVech A.vech = A := by
  ext i j
  rcases le_or_gt i j with hle | hgt
  · simp [hle]
  · rw [symmOfVech_apply_of_gt _ hgt, vech_apply]
    exact hA.apply i j

/-- `Matrix.symmOfVech` is injective. -/
theorem symmOfVech_injective : Function.Injective (symmOfVech (R := R) (ι := ι)) :=
  Function.LeftInverse.injective vech_symmOfVech

/-- Symmetric reconstruction of the zero half-vector is the zero matrix. -/
@[simp]
theorem symmOfVech_zero [Zero R] : symmOfVech (0 : HalfVecIdx ι → R) = 0 := by
  ext i j
  simp [symmOfVech_apply_min_max]

/-- Symmetric reconstruction preserves addition. -/
@[simp]
theorem symmOfVech_add [Add R] (u v : HalfVecIdx ι → R) :
    symmOfVech (u + v) = symmOfVech u + symmOfVech v := by
  ext i j
  simp [symmOfVech_apply_min_max]

/-- Symmetric reconstruction preserves subtraction. -/
@[simp]
theorem symmOfVech_sub [Sub R] (u v : HalfVecIdx ι → R) :
    symmOfVech (u - v) = symmOfVech u - symmOfVech v := by
  ext i j
  simp [symmOfVech_apply_min_max]

/-- Symmetric reconstruction preserves negation. -/
@[simp]
theorem symmOfVech_neg [Neg R] (v : HalfVecIdx ι → R) :
    symmOfVech (-v) = -symmOfVech v := by
  ext i j
  simp [symmOfVech_apply_min_max]

/-- Symmetric reconstruction preserves scalar multiplication. -/
@[simp]
theorem symmOfVech_smul {S : Type*} [SMul S R] (c : S) (v : HalfVecIdx ι → R) :
    symmOfVech (c • v) = c • symmOfVech v := by
  ext i j
  simp [symmOfVech_apply_min_max]

/-- Symmetric reconstruction preserves finite sums. -/
@[simp]
theorem symmOfVech_sum {κ : Type*} [AddCommMonoid R] (s : Finset κ) (f : κ → HalfVecIdx ι → R) :
    symmOfVech (∑ k ∈ s, f k) = ∑ k ∈ s, symmOfVech (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

end SymmOfVech

/-- Bundled `R`-linear map `Matrix.symmOfVech` from `HalfVecIdx ι → R` to `Matrix ι ι R`. -/
def symmOfVechLinearMap (R ι : Type*) [Semiring R] [LinearOrder ι] :
    (HalfVecIdx ι → R) →ₗ[R] Matrix ι ι R where
  toFun := symmOfVech
  map_add' := symmOfVech_add
  map_smul' := symmOfVech_smul

section SymmOfVechLinearMap

variable {R ι : Type*} [Semiring R] [LinearOrder ι]

/-- Definitional expansion of `Matrix.symmOfVechLinearMap`. -/
theorem symmOfVechLinearMap_def :
    symmOfVechLinearMap R ι =
      { toFun := symmOfVech, map_add' := symmOfVech_add, map_smul' := symmOfVech_smul } := rfl

/-- The underlying function of `Matrix.symmOfVechLinearMap R ι` is `Matrix.symmOfVech`. -/
theorem coe_symmOfVechLinearMap : ⇑(symmOfVechLinearMap R ι) = symmOfVech := rfl

/-- Evaluating `Matrix.symmOfVechLinearMap R ι` at `v` yields `symmOfVech v`. -/
@[simp, grind =]
theorem symmOfVechLinearMap_apply (v : HalfVecIdx ι → R) :
    symmOfVechLinearMap R ι v = symmOfVech v := rfl

end SymmOfVechLinearMap

section SymmSubtype

variable {R ι : Type*}

/-- Zero symmetric matrix in `{ A : Matrix ι ι R // A.IsSymm }`. -/
instance instZeroSymmSubtype [Zero R] : Zero { A : Matrix ι ι R // A.IsSymm } :=
  ⟨⟨0, isSymm_zero⟩⟩

/-- Entrywise addition on `{ A : Matrix ι ι R // A.IsSymm }`. -/
instance instAddSymmSubtype [Add R] : Add { A : Matrix ι ι R // A.IsSymm } :=
  ⟨fun A B ↦ ⟨A.val + B.val, A.property.add B.property⟩⟩

/-- Entrywise negation on `{ A : Matrix ι ι R // A.IsSymm }`. -/
instance instNegSymmSubtype [Neg R] : Neg { A : Matrix ι ι R // A.IsSymm } :=
  ⟨fun A ↦ ⟨-A.val, A.property.neg⟩⟩

/-- Entrywise subtraction on `{ A : Matrix ι ι R // A.IsSymm }`. -/
instance instSubSymmSubtype [Sub R] : Sub { A : Matrix ι ι R // A.IsSymm } :=
  ⟨fun A B ↦ ⟨A.val - B.val, A.property.sub B.property⟩⟩

/-- Scalar multiplication on `{ A : Matrix ι ι R // A.IsSymm }`. -/
instance instSMulSymmSubtype {S : Type*} [SMul S R] :
    SMul S { A : Matrix ι ι R // A.IsSymm } :=
  ⟨fun c A ↦ ⟨c • A.val, A.property.smul c⟩⟩

/-- Additive commutative monoid structure on `{ A : Matrix ι ι R // A.IsSymm }`. -/
instance instAddCommMonoidSymmSubtype [AddCommMonoid R] :
    AddCommMonoid { A : Matrix ι ι R // A.IsSymm } :=
  Subtype.coe_injective.addCommMonoid Subtype.val rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Additive commutative group structure on `{ A : Matrix ι ι R // A.IsSymm }`. -/
instance instAddCommGroupSymmSubtype [AddCommGroup R] :
    AddCommGroup { A : Matrix ι ι R // A.IsSymm } :=
  Subtype.coe_injective.addCommGroup Subtype.val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `S`-module structure on `{ A : Matrix ι ι R // A.IsSymm }`. -/
instance instModuleSymmSubtype {S : Type*} [Semiring S] [AddCommMonoid R] [Module S R] :
    Module S { A : Matrix ι ι R // A.IsSymm } :=
  Subtype.coe_injective.module S
    { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

@[simp, norm_cast]
theorem coe_zero_isSymm [Zero R] :
    ((0 : { A : Matrix ι ι R // A.IsSymm }) : Matrix ι ι R) = 0 := rfl

@[simp, norm_cast]
theorem coe_add_isSymm [Add R] (A B : { A : Matrix ι ι R // A.IsSymm }) :
    ((A + B : { A : Matrix ι ι R // A.IsSymm }) : Matrix ι ι R) = A.val + B.val := rfl

@[simp, norm_cast]
theorem coe_neg_isSymm [Neg R] (A : { A : Matrix ι ι R // A.IsSymm }) :
    ((-A : { A : Matrix ι ι R // A.IsSymm }) : Matrix ι ι R) = -A.val := rfl

@[simp, norm_cast]
theorem coe_sub_isSymm [Sub R] (A B : { A : Matrix ι ι R // A.IsSymm }) :
    ((A - B : { A : Matrix ι ι R // A.IsSymm }) : Matrix ι ι R) = A.val - B.val := rfl

@[simp, norm_cast]
theorem coe_smul_isSymm {S : Type*} [SMul S R] (c : S) (A : { A : Matrix ι ι R // A.IsSymm }) :
    ((c • A : { A : Matrix ι ι R // A.IsSymm }) : Matrix ι ι R) = c • A.val := rfl

end SymmSubtype

/-- Bundled `R`-linear equivalence identifying the symmetric matrix module
`{ A : Matrix ι ι R // A.IsSymm }` with `HalfVecIdx ι → R` via `Matrix.vech` and
`Matrix.symmOfVech`. -/
def vechLinearEquiv (R ι : Type*) [Semiring R] [LinearOrder ι] :
    { A : Matrix ι ι R // A.IsSymm } ≃ₗ[R] (HalfVecIdx ι → R) where
  toFun A := A.val.vech
  invFun v := ⟨symmOfVech v, isSymm_symmOfVech v⟩
  map_add' A B := vech_add A.val B.val
  map_smul' c A := vech_smul c A.val
  left_inv A := Subtype.ext (symmOfVech_vech A.property)
  right_inv v := vech_symmOfVech v

section VechLinearEquiv

variable {R ι : Type*} [Semiring R] [LinearOrder ι]

/-- Definitional expansion of `Matrix.vechLinearEquiv`. -/
theorem vechLinearEquiv_def :
    vechLinearEquiv R ι =
      { toFun := fun A ↦ A.val.vech
        invFun := fun v ↦ ⟨symmOfVech v, isSymm_symmOfVech v⟩
        map_add' := fun A B ↦ vech_add A.val B.val
        map_smul' := fun c A ↦ vech_smul c A.val
        left_inv := fun A ↦ Subtype.ext (symmOfVech_vech A.property)
        right_inv := vech_symmOfVech } := rfl

/-- Coercion equation for `Matrix.vechLinearEquiv R ι A`. -/
theorem coe_vechLinearEquiv_apply (A : { A : Matrix ι ι R // A.IsSymm }) :
    vechLinearEquiv R ι A = A.val.vech := rfl

/-- Evaluation of `Matrix.vechLinearEquiv R ι A` at `u : HalfVecIdx ι` returns `A.1 u.1.1 u.1.2`.
-/
@[simp, grind =]
theorem vechLinearEquiv_apply (A : { A : Matrix ι ι R // A.IsSymm }) (u : HalfVecIdx ι) :
    vechLinearEquiv R ι A u = A.val u.val.1 u.val.2 := rfl

/-- Coercion to `Matrix ι ι R` of `(Matrix.vechLinearEquiv R ι).symm v` equals `symmOfVech v`. -/
@[simp, grind =]
theorem vechLinearEquiv_symm_apply (v : HalfVecIdx ι → R) :
    ((vechLinearEquiv R ι).symm v : Matrix ι ι R) = symmOfVech v := rfl

/-- Subtype-level inverse evaluation of `Matrix.vechLinearEquiv R ι` at `v : HalfVecIdx ι → R`. -/
theorem vechLinearEquiv_symm_eq_mk (v : HalfVecIdx ι → R) :
    (vechLinearEquiv R ι).symm v = ⟨symmOfVech v, isSymm_symmOfVech v⟩ := rfl

end VechLinearEquiv

/-- Reconstructing from `A.1.vech` recovers `A.1` for any symmetric subtype element `A`. -/
@[simp]
theorem symmOfVech_coe_vech {R ι : Type*} [LinearOrder ι] (A : { A : Matrix ι ι R // A.IsSymm }) :
    symmOfVech A.val.vech = A.val :=
  symmOfVech_vech A.property

/-- Over any field `K`, the module `{ A : Matrix ι ι K // A.IsSymm }` has dimension
`Fintype.card (HalfVecIdx ι)`. -/
theorem finrank_symmMatrix (K ι : Type*) [Field K] [Fintype ι] [LinearOrder ι] :
    Module.finrank K { A : Matrix ι ι K // A.IsSymm } = Fintype.card (HalfVecIdx ι) := by
  rw [(vechLinearEquiv K ι).finrank_eq, Module.finrank_fintype_fun_eq_card]

/-! ### 4. The Magnus–Neudecker duplication and elimination matrices -/

/-- The Magnus–Neudecker duplication matrix `D : Matrix (ι × ι) (HalfVecIdx ι) R` over a
semiring `R`, sending `v : HalfVecIdx ι → R` to `(symmOfVech v).vec`. -/
def duplicationMatrix (R ι : Type*) [Semiring R] [LinearOrder ι] [DecidableEq ι] :
    Matrix (ι × ι) (HalfVecIdx ι) R :=
  Matrix.of fun p q ↦ if q.val = (min p.1 p.2, max p.1 p.2) then 1 else 0

/-- The Magnus–Neudecker elimination matrix `L : Matrix (HalfVecIdx ι) (ι × ι) R` over a
semiring `R`, picking out the upper-triangular entries of `A.vec` (a left inverse to
`Matrix.duplicationMatrix`). -/
def eliminationMatrix (R ι : Type*) [Semiring R] [LE ι] [DecidableEq ι] :
    Matrix (HalfVecIdx ι) (ι × ι) R :=
  Matrix.of fun q p ↦ if p = (q.val.2, q.val.1) then 1 else 0

section DuplicationMatrixAPI

variable {R ι : Type*} [Semiring R] [LinearOrder ι] [DecidableEq ι]

/-- Definitional expansion of `Matrix.duplicationMatrix`. -/
theorem duplicationMatrix_def :
    duplicationMatrix R ι =
      Matrix.of fun p q ↦ if q.val = (min p.1 p.2, max p.1 p.2) then 1 else 0 := rfl

/-- Entrywise formula for `Matrix.duplicationMatrix R ι`. -/
@[simp, grind =]
theorem duplicationMatrix_apply (p : ι × ι) (q : HalfVecIdx ι) :
    duplicationMatrix R ι p q = if q.val = (min p.1 p.2, max p.1 p.2) then 1 else 0 := rfl

/-- Definitional expansion of `Matrix.eliminationMatrix`. -/
theorem eliminationMatrix_def :
    eliminationMatrix R ι = Matrix.of fun q p ↦ if p = (q.val.2, q.val.1) then 1 else 0 := rfl

/-- Entrywise formula for `Matrix.eliminationMatrix R ι`. -/
@[simp, grind =]
theorem eliminationMatrix_apply (q : HalfVecIdx ι) (p : ι × ι) :
    eliminationMatrix R ι q p = if p = (q.val.2, q.val.1) then 1 else 0 := rfl

end DuplicationMatrixAPI

section DuplicationMatrixProps

variable {R ι : Type*} [Semiring R] [Fintype ι] [LinearOrder ι] [DecidableEq ι]

/-- Multiplying `Matrix.duplicationMatrix R ι` on the right by `v : HalfVecIdx ι → R` yields
the column-stacking vectorization `(symmOfVech v).vec`. -/
theorem duplicationMatrix_mulVec_eq_vec_symmOfVech (v : HalfVecIdx ι → R) :
    duplicationMatrix R ι *ᵥ v = (symmOfVech v).vec := by
  ext ⟨j, i⟩
  rw [mulVec, dotProduct, vec]
  have huniq : ∀ q : HalfVecIdx ι, q ≠ ⟨(min j i, max j i), min_le_max⟩ →
      duplicationMatrix R ι (j, i) q * v q = 0 := by
    intro q hq
    have hne : q.val ≠ (min j i, max j i) := fun h ↦ hq (Subtype.ext h)
    simp [hne]
  rw [Fintype.sum_eq_single ⟨(min j i, max j i), min_le_max⟩ huniq]
  simp only [duplicationMatrix_apply, ↓reduceIte, one_mul]
  rw [symmOfVech_apply_min_max]
  simp [min_comm, max_comm]

/-- For every symmetric matrix `A`, `duplicationMatrix R ι *ᵥ A.vech = A.vec`. -/
theorem duplicationMatrix_mulVec_vech {A : Matrix ι ι R} (hA : A.IsSymm) :
    duplicationMatrix R ι *ᵥ A.vech = A.vec := by
  rw [duplicationMatrix_mulVec_eq_vec_symmOfVech, symmOfVech_vech hA]

/-- `Matrix.duplicationMatrix R ι *ᵥ ·` is injective on `HalfVecIdx ι → R`. -/
theorem mulVec_duplicationMatrix_injective :
    Function.Injective (duplicationMatrix R ι).mulVec := by
  intro u v huv
  rw [duplicationMatrix_mulVec_eq_vec_symmOfVech, duplicationMatrix_mulVec_eq_vec_symmOfVech,
    vec_inj] at huv
  rw [← vech_symmOfVech u, ← vech_symmOfVech v, huv]

/-- A matrix's column-stacking vectorization lies in the image of `Matrix.duplicationMatrix R ι`
if and only if the matrix is symmetric. -/
theorem vec_isSymm_iff_mem_range_duplicationMatrix (A : Matrix ι ι R) :
    (∃ v, duplicationMatrix R ι *ᵥ v = A.vec) ↔ A.IsSymm := by
  constructor
  · rintro ⟨v, hv⟩
    rw [duplicationMatrix_mulVec_eq_vec_symmOfVech, vec_inj] at hv
    rw [← hv]
    exact isSymm_symmOfVech v
  · intro hA
    exact ⟨A.vech, duplicationMatrix_mulVec_vech hA⟩

/-- Bridge to `Matrix.vecLinearEquiv`: unstacking `duplicationMatrix R ι *ᵥ v` recovers
`symmOfVech v`. -/
theorem vecLinearEquiv_symm_duplicationMatrix_mulVec (v : HalfVecIdx ι → R) :
    (vecLinearEquiv R).symm (duplicationMatrix R ι *ᵥ v) = symmOfVech v := by
  rw [duplicationMatrix_mulVec_eq_vec_symmOfVech, vecLinearEquiv_symm_vec]

/-- Bridge to `Matrix.vecLinearEquiv`: for symmetric `A`, unstacking
`duplicationMatrix R ι *ᵥ A.vech` recovers `A`. -/
theorem vecLinearEquiv_symm_duplicationMatrix_mulVec_vech {A : Matrix ι ι R} (hA : A.IsSymm) :
    (vecLinearEquiv R).symm (duplicationMatrix R ι *ᵥ A.vech) = A := by
  rw [duplicationMatrix_mulVec_vech hA, vecLinearEquiv_symm_vec]

/-- Left multiplication of `duplicationMatrix R ι` by the square Kronecker commutation matrix
`kroneckerComm R ι ι` leaves `duplicationMatrix R ι` invariant (`K * D = D`). -/
@[simp]
theorem kroneckerComm_mul_duplicationMatrix :
    kroneckerComm R ι ι * duplicationMatrix R ι = duplicationMatrix R ι := by
  ext ⟨i, j⟩ q
  rw [kroneckerComm_mul]
  simp [min_comm, max_comm]

/-- Acting by `Matrix.eliminationMatrix R ι` on `A.vec` extracts `A.vech` for any matrix `A`. -/
theorem eliminationMatrix_mulVec_vec (A : Matrix ι ι R) :
    eliminationMatrix R ι *ᵥ A.vec = A.vech := by
  ext ⟨⟨i, j⟩, hij⟩
  rw [mulVec, dotProduct]
  have huniq : ∀ p : ι × ι, p ≠ (j, i) →
      eliminationMatrix R ι ⟨(i, j), hij⟩ p * A.vec p = 0 := by
    intro p hp
    simp [hp]
  rw [Fintype.sum_eq_single (j, i) huniq]
  simp

/-- The elimination matrix is a left inverse to the duplication matrix: `L * D = 1`. -/
@[simp]
theorem eliminationMatrix_mul_duplicationMatrix :
    eliminationMatrix R ι * duplicationMatrix R ι = 1 := by
  apply ext_of_mulVec_single
  intro q
  rw [← mulVec_mulVec, duplicationMatrix_mulVec_eq_vec_symmOfVech,
    eliminationMatrix_mulVec_vec, vech_symmOfVech, one_mulVec]

end DuplicationMatrixProps

section DuplicationMatrixCommSemiring

variable {R ι : Type*} [CommSemiring R] [Fintype ι] [LinearOrder ι] [DecidableEq ι]

/-- Linear-map range reformulation of `Matrix.vec_isSymm_iff_mem_range_duplicationMatrix`. -/
theorem vec_mem_range_mulVecLin_duplicationMatrix_iff (A : Matrix ι ι R) :
    A.vec ∈ LinearMap.range (duplicationMatrix R ι).mulVecLin ↔ A.IsSymm :=
  vec_isSymm_iff_mem_range_duplicationMatrix A

/-- Congruence vectorization identity `(B ⊗ₖ B) *ᵥ (D *ᵥ A.vech) = D *ᵥ (B * A * Bᵀ).vech`
for symmetric `A`. -/
theorem kronecker_self_mulVec_duplicationMatrix_mulVec_vech
    (B : Matrix ι ι R) {A : Matrix ι ι R} (hA : A.IsSymm) :
    (B ⊗ₖ B) *ᵥ (duplicationMatrix R ι *ᵥ A.vech) =
      duplicationMatrix R ι *ᵥ (B * A * Bᵀ).vech := by
  have hsymm : (B * A * Bᵀ).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]
  rw [duplicationMatrix_mulVec_vech hA, kronecker_mulVec_vec, duplicationMatrix_mulVec_vech hsymm]

/-- Lyapunov vectorization identity `(B ⊕ₖ B) *ᵥ (D *ᵥ A.vech) = D *ᵥ (B * A + A * Bᵀ).vech`
for symmetric `A`. -/
theorem kroneckerSum_self_mulVec_duplicationMatrix_mulVec_vech
    (B : Matrix ι ι R) {A : Matrix ι ι R} (hA : A.IsSymm) :
    kroneckerSum B B *ᵥ (duplicationMatrix R ι *ᵥ A.vech) =
      duplicationMatrix R ι *ᵥ (B * A + A * Bᵀ).vech := by
  have hsymm : (B * A + A * Bᵀ).IsSymm := by
    rw [IsSymm, transpose_add, transpose_mul, transpose_mul, transpose_transpose, hA.eq, add_comm]
  rw [duplicationMatrix_mulVec_vech hA, ← vec_add_mul_transpose_eq_kroneckerSum_mulVec,
    duplicationMatrix_mulVec_vech hsymm]

end DuplicationMatrixCommSemiring

section DuplicationMatrixRingAndField

/-- Over any ring `R`, `M * duplicationMatrix R ι` acts injectively on `HalfVecIdx ι → R` if
and only if `M *ᵥ A.vec = 0` forces `A = 0` for every symmetric `A : Matrix ι ι R`. -/
theorem mulVec_mul_duplicationMatrix_injective_iff {R κ ι : Type*} [Ring R]
    [Fintype ι] [LinearOrder ι] [DecidableEq ι] (M : Matrix κ (ι × ι) R) :
    Function.Injective (M * duplicationMatrix R ι).mulVec ↔
      ∀ A : Matrix ι ι R, A.IsSymm → M *ᵥ A.vec = 0 → A = 0 := by
  constructor
  · intro hinj A hA hMA
    have hzero : (M * duplicationMatrix R ι) *ᵥ A.vech =
        (M * duplicationMatrix R ι) *ᵥ 0 := by
      rw [← mulVec_mulVec, duplicationMatrix_mulVec_vech hA, hMA, mulVec_zero]
    have hvech : A.vech = 0 := hinj hzero
    rw [← symmOfVech_vech hA, hvech, symmOfVech_zero]
  · intro h u v huv
    rw [← sub_eq_zero]
    have hsub : (M * duplicationMatrix R ι) *ᵥ (u - v) = 0 := by
      rw [mulVec_sub, huv, sub_self]
    rw [← mulVec_mulVec, duplicationMatrix_mulVec_eq_vec_symmOfVech] at hsub
    have hsymm : symmOfVech (u - v) = 0 := h _ (isSymm_symmOfVech _) hsub
    have hvech := congr_arg vech hsymm
    rwa [vech_symmOfVech, vech_zero] at hvech

/-- Over any field `K`, the duplication matrix `Matrix.duplicationMatrix K ι` has full column rank
`Fintype.card (HalfVecIdx ι)`. -/
@[simp, grind =]
theorem rank_duplicationMatrix (K ι : Type*) [Field K] [Fintype ι] [LinearOrder ι]
    [DecidableEq ι] : (duplicationMatrix K ι).rank = Fintype.card (HalfVecIdx ι) :=
  (rank_eq_card_iff_mulVec_injective (duplicationMatrix K ι)).mpr
    mulVec_duplicationMatrix_injective

/-- Over any field `K`, the `Fin n` duplication matrix has rank `n * (n + 1) / 2`. -/
theorem rank_duplicationMatrix_fin (K : Type*) (n : ℕ) [Field K] :
    (duplicationMatrix K (Fin n)).rank = n * (n + 1) / 2 := by
  rw [rank_duplicationMatrix, card_halfVecIdx_fin]

/-- Over any field `K`, a matrix `M : Matrix κ (ι × ι) K` satisfies
`(M * duplicationMatrix K ι).rank = Fintype.card (HalfVecIdx ι)` if and only if
`M *ᵥ A.vec = 0` has no nonzero symmetric solution `A : Matrix ι ι K`. -/
theorem rank_mul_duplicationMatrix_eq_iff {K κ ι : Type*} [Field K] [Fintype ι]
    [LinearOrder ι] [DecidableEq ι] (M : Matrix κ (ι × ι) K) :
    (M * duplicationMatrix K ι).rank = Fintype.card (HalfVecIdx ι) ↔
      ∀ A : Matrix ι ι K, A.IsSymm → M *ᵥ A.vec = 0 → A = 0 :=
  (rank_eq_card_iff_mulVec_injective (M * duplicationMatrix K ι)).trans
    (mulVec_mul_duplicationMatrix_injective_iff M)

/-- Specialization of `Matrix.rank_mul_duplicationMatrix_eq_iff` to `Fin n`. -/
theorem rank_mul_duplicationMatrix_fin_eq_iff {K κ : Type*} [Field K] {n : ℕ}
    (M : Matrix κ (Fin n × Fin n) K) :
    (M * duplicationMatrix K (Fin n)).rank = n * (n + 1) / 2 ↔
      ∀ A : Matrix (Fin n) (Fin n) K, A.IsSymm → M *ᵥ A.vec = 0 → A = 0 := by
  rw [← card_halfVecIdx_fin n]
  exact rank_mul_duplicationMatrix_eq_iff M

end DuplicationMatrixRingAndField

/-! ### 5. Concrete `Fin 2` non-vacuity and sharpness witnesses -/

section Witnesses

private def symmFinTwo {R : Type*} (a b c : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then b else c)

private lemma isSymm_symmFinTwo {R : Type*} (a b c : R) : (symmFinTwo a b c).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symmFinTwo]

/-- Positive `Fin 2` symmetric reconstruction witness over any semiring `R`: the symmetric `2 × 2`
matrix with entries `a, b, c` is reconstructed exactly by `Matrix.duplicationMatrix R (Fin 2)` and
`Matrix.vecLinearEquiv`. -/
theorem duplicationMatrix_fin_two_mulVec_vech_witness {R : Type*} [Semiring R] (a b c : R) :
    let S : Matrix (Fin 2) (Fin 2) R :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then b else c)
    S.IsSymm ∧ duplicationMatrix R (Fin 2) *ᵥ S.vech = S.vec ∧
      (vecLinearEquiv R).symm (duplicationMatrix R (Fin 2) *ᵥ S.vech) = S := by
  have hS : (symmFinTwo a b c).IsSymm := isSymm_symmFinTwo a b c
  exact ⟨hS, duplicationMatrix_mulVec_vech hS,
    vecLinearEquiv_symm_duplicationMatrix_mulVec_vech hS⟩

/-- Positive `Fin 2` range witness over any commutative semiring `R`: every symmetric `2 × 2`
matrix's vectorization belongs to `LinearMap.range (duplicationMatrix R (Fin 2)).mulVecLin`. -/
theorem duplicationMatrix_fin_two_mem_range_witness {R : Type*} [CommSemiring R] (a b c : R) :
    let S : Matrix (Fin 2) (Fin 2) R :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then b else c)
    S.IsSymm ∧ S.vec ∈ LinearMap.range (duplicationMatrix R (Fin 2)).mulVecLin := by
  have hS : (symmFinTwo a b c).IsSymm := isSymm_symmFinTwo a b c
  exact ⟨hS, (vec_mem_range_mulVecLin_duplicationMatrix_iff _).mpr hS⟩

/-- Negative sharpness witness on `Fin 2`: over any nontrivial commutative semiring `R`, the
upper-triangular matrix unit `Matrix.single 0 1 1` is not symmetric, its vectorization does not
lie in `LinearMap.range (duplicationMatrix R (Fin 2)).mulVecLin`, and
`duplicationMatrix R (Fin 2) *ᵥ N.vech ≠ N.vec`. -/
theorem not_mem_range_duplicationMatrix_fin_two_witness (R : Type*) [CommSemiring R]
    [Nontrivial R] :
    let N : Matrix (Fin 2) (Fin 2) R := Matrix.single 0 1 1
    ¬ N.IsSymm ∧
      N.vec ∉ LinearMap.range (duplicationMatrix R (Fin 2)).mulVecLin ∧
      duplicationMatrix R (Fin 2) *ᵥ N.vech ≠ N.vec := by
  let N : Matrix (Fin 2) (Fin 2) R := Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : R)
  have hnotSymm : ¬ N.IsSymm := by
    intro h
    have h01 := h.apply 0 1
    simp [N] at h01
  have hnotMem : N.vec ∉ LinearMap.range (duplicationMatrix R (Fin 2)).mulVecLin := by
    rwa [vec_mem_range_mulVecLin_duplicationMatrix_iff]
  have hne : duplicationMatrix R (Fin 2) *ᵥ N.vech ≠ N.vec := fun heq ↦
    hnotMem ⟨N.vech, heq⟩
  exact ⟨hnotSymm, hnotMem, hne⟩

/-- Concrete rank witness on `Fin 2`: over any field `K`, `(duplicationMatrix K (Fin 2)).rank = 3`.
-/
theorem rank_duplicationMatrix_fin_two_witness (K : Type*) [Field K] :
    (duplicationMatrix K (Fin 2)).rank = 3 := by
  rw [rank_duplicationMatrix_fin]

/-- Combined positive symmetric reconstruction and negative non-symmetric sharpness witnesses on
`Fin 2` over any nontrivial commutative semiring `R`. -/
theorem exists_duplicationMatrix_fin_two_witnesses (R : Type*) [CommSemiring R] [Nontrivial R] :
    (∃ S : Matrix (Fin 2) (Fin 2) R,
      S.IsSymm ∧ S 0 1 ≠ 0 ∧
        S.vec ∈ LinearMap.range (duplicationMatrix R (Fin 2)).mulVecLin ∧
        (vecLinearEquiv R).symm (duplicationMatrix R (Fin 2) *ᵥ S.vech) = S) ∧
    (∃ N : Matrix (Fin 2) (Fin 2) R,
      ¬ N.IsSymm ∧
        N.vec ∉ LinearMap.range (duplicationMatrix R (Fin 2)).mulVecLin ∧
        duplicationMatrix R (Fin 2) *ᵥ N.vech ≠ N.vec) := by
  refine ⟨⟨symmFinTwo 1 1 0, ?_⟩, ⟨Matrix.single 0 1 1,
    not_mem_range_duplicationMatrix_fin_two_witness R⟩⟩
  have hS : (symmFinTwo (1 : R) 1 0).IsSymm := isSymm_symmFinTwo 1 1 0
  refine ⟨hS, by simp [symmFinTwo], (vec_mem_range_mulVecLin_duplicationMatrix_iff _).mpr hS,
    vecLinearEquiv_symm_duplicationMatrix_mulVec_vech hS⟩

/-- Concrete `Fin 2` full-rank and rank-drop witnesses for
`Matrix.rank_mul_duplicationMatrix_eq_iff` over any field `K`:
`eliminationMatrix K (Fin 2) * duplicationMatrix K (Fin 2)` has rank `3`, while
the skew-projection functional `M` annihilating symmetric matrices gives rank `0 < 3`. -/
theorem exists_rank_mul_duplicationMatrix_fin_two_witnesses (K : Type*) [Field K] :
    (∃ M : Matrix (HalfVecIdx (Fin 2)) (Fin 2 × Fin 2) K,
      (M * duplicationMatrix K (Fin 2)).rank = 3 ∧
      ∀ A : Matrix (Fin 2) (Fin 2) K, A.IsSymm → M *ᵥ A.vec = 0 → A = 0) ∧
    (∃ M : Matrix (Fin 1) (Fin 2 × Fin 2) K,
      (M * duplicationMatrix K (Fin 2)).rank = 0 ∧
      ∃ A : Matrix (Fin 2) (Fin 2) K, A.IsSymm ∧ A ≠ 0 ∧ M *ᵥ A.vec = 0) := by
  refine ⟨⟨eliminationMatrix K (Fin 2), ?_, ?_⟩, ?_⟩
  · rw [eliminationMatrix_mul_duplicationMatrix, rank_one, card_halfVecIdx_fin]
  · intro A hA hMA
    rw [← symmOfVech_vech hA, ← eliminationMatrix_mulVec_vec A, hMA, symmOfVech_zero]
  · let M : Matrix (Fin 1) (Fin 2 × Fin 2) K :=
      Matrix.of fun _ p ↦ if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0
    have hkill : ∀ A : Matrix (Fin 2) (Fin 2) K, A.IsSymm → M *ᵥ A.vec = 0 := by
      intro A hA
      ext i
      fin_cases i
      simp only [M, mulVec, dotProduct, of_apply, vec, Pi.zero_apply]
      rw [Fintype.sum_prod_type]
      simp [Fin.sum_univ_two, hA.apply 0 1]
    have hmul0 : M * duplicationMatrix K (Fin 2) = 0 := by
      apply ext_of_mulVec_single
      intro q
      rw [← mulVec_mulVec, duplicationMatrix_mulVec_eq_vec_symmOfVech,
        hkill _ (isSymm_symmOfVech _), zero_mulVec]
    refine ⟨M, by rw [hmul0, rank_zero], 1, isSymm_one, one_ne_zero, hkill 1 isSymm_one⟩

end Witnesses

end Matrix
