module

public import PaperLib.Analysis.OperatorAlgebraClassification.MatrixStability
public import Mathlib.Data.Finsupp.Basic
public import TauCeti.Analysis.CStarAlgebra.Completion
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# Compact Stabilization $\mathcal{K} \otimes A$

Constructs the compact stabilization `CompactStabilization A` of any (possibly non-unital) complex
$C^*$-algebra `A` as the completion of the $*$-algebra `FinMat A` of finitely supported
$\mathbb{N} \times \mathbb{N}$ matrices over `A` equipped with the inductive $C^*$-norm inherited
from `CStarMatrix (Fin n) (Fin n) A`.

## Main declarations

- Zero-padding and finite-matrix norm bounds: `padZeroHom`, `padZeroHom_injective`,
  `norm_padZeroHom`, `singleCStarMat`, `diagSingleHom`, `norm_singleCStarMat`,
  `norm_cstarMatrix_le_sum`.
- Finitely supported matrices `FinMat A`: `FinMat.bound`, `FinMat.toMatrix`, `FinMat.ofMatrix`,
  `FinMat.single`, `FinMat.ofMatrixHom`, `FinMat.norm_map_le`, and the canonical $C^*$-ring and
  `[Nontrivial]` instances on `FinMat A`.
- Compact stabilization `CompactStabilization A`: `CompactStabilization.instCStarRing`,
  `CompactStabilization.instNonUnitalCStarAlgebra`, `CompactStabilization.instNontrivial`,
  `CompactStabilization.ofFinMat`, `CompactStabilization.single`,
  `CompactStabilization.cornerMat`, `CompactStabilization.cornerToCompact`,
  `CompactStabilization.lift`, `CompactStabilization.ext_hom`, `CompactStabilization.finMatMap`,
  and functoriality `CompactStabilization.map`.
-/

public section

open scoped CStarAlgebra ComplexOrder Matrix

namespace CStarAlgebra

/-! ### Zero-Padding and Norm Bounds on `CStarMatrix` -/

section MatrixNormHelpers

/-- Upper-left zero-padding embedding $M_m(A) \hookrightarrow M_n(A)$ for $m \le n$. -/
@[expose] def padZeroHom {m n : ℕ} (h : m ≤ n) (A : Type*) [NonUnitalCStarAlgebra A] :
    CStarMatrix (Fin m) (Fin m) A →⋆ₙₐ[ℂ] CStarMatrix (Fin n) (Fin n) A where
  toFun M := CStarMatrix.ofMatrix <| Matrix.of fun i j ↦
    if hi : i.val < m then if hj : j.val < m then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0
  map_smul' c M := by
    ext i j; simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.smul_apply]
    split_ifs <;> simp
  map_zero' := by ext i j; simp
  map_add' M₁ M₂ := by
    ext i j; simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.add_apply]
    split_ifs <;> simp
  map_mul' M₁ M₂ := by
    ext i j
    rw [CStarMatrix.mul_apply]
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    by_cases hi : i.val < m <;> by_cases hj : j.val < m
    · simp only [hi, hj, ↓reduceDIte, CStarMatrix.mul_apply]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ k.val < m)]
      have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ k.val < m),
          (if hk : k.val < m then M₁ ⟨i.val, hi⟩ ⟨k.val, hk⟩ else 0) *
          (if hk : k.val < m then M₂ ⟨k.val, hk⟩ ⟨j.val, hj⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hk' : ¬ k.val < m := (Finset.mem_filter.mp hk).2
          simp [hk']
      rw [hzero, add_zero]
      symm
      refine Finset.sum_nbij (fun k : Fin m ↦ Fin.castLE h k) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩
      · intro k₁ _ k₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro k hk
        have hk' : k.val < m := (Finset.mem_filter.mp hk).2
        exact ⟨⟨k.val, hk'⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro k _; simp [k.isLt]
    · simp only [hi, hj, ↓reduceDIte]
      exact (Finset.sum_eq_zero fun k _ ↦ by split_ifs <;> simp).symm
    · simp only [hi, ↓reduceDIte]
      exact (Finset.sum_eq_zero fun k _ ↦ by simp).symm
    · simp only [hi, ↓reduceDIte]
      exact (Finset.sum_eq_zero fun k _ ↦ by simp).symm
  map_star' M := by
    ext i j; simp only [CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    by_cases hi : i.val < m <;> by_cases hj : j.val < m <;> simp [hi, hj]

/-- Entrywise evaluation formula for `padZeroHom`. -/
lemma padZeroHom_apply {A : Type*} [NonUnitalCStarAlgebra A] {m n : ℕ} (h : m ≤ n)
    (M : CStarMatrix (Fin m) (Fin m) A) (i j : Fin n) :
    padZeroHom h A M i j =
      if hi : i.val < m then if hj : j.val < m then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0 := rfl

/-- The upper-left zero-padding embedding `padZeroHom h A` is injective. -/
lemma padZeroHom_injective {A : Type*} [NonUnitalCStarAlgebra A] {m n : ℕ} (h : m ≤ n) :
    Function.Injective (padZeroHom h A) := fun M₁ M₂ hM ↦ by
  ext i j
  have h1 := congrFun (congrFun hM (Fin.castLE h i)) (Fin.castLE h j)
  simpa [padZeroHom_apply, i.isLt, j.isLt] using h1

/-- The upper-left zero-padding embedding `padZeroHom h A` is isometric. -/
lemma norm_padZeroHom {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {m n : ℕ} (h : m ≤ n) (M : CStarMatrix (Fin m) (Fin m) A) :
    ‖padZeroHom h A M‖ = ‖M‖ :=
  NonUnitalStarAlgHom.norm_map (padZeroHom h A) (padZeroHom_injective h) M

/-- Single-entry matrix unit $E_{i,j}(a) \in M_m(A)$. -/
@[expose] def singleCStarMat {A : Type*} [NonUnitalCStarAlgebra A] {m : ℕ} (i j : Fin m)
    (a : A) :
    CStarMatrix (Fin m) (Fin m) A :=
  CStarMatrix.ofMatrix <| Matrix.of fun r s ↦ if r = i ∧ s = j then a else 0

/-- Entrywise evaluation formula for `singleCStarMat`. -/
lemma singleCStarMat_apply {A : Type*} [NonUnitalCStarAlgebra A] {m : ℕ} (i j r s : Fin m)
    (a : A) :
    singleCStarMat i j a r s = if r = i ∧ s = j then a else 0 := rfl

/-- Diagonal single-entry embedding $a \mapsto E_{j,j}(a)$ as a `NonUnitalStarAlgHom`. -/
@[expose] def diagSingleHom {m : ℕ} (j : Fin m) (A : Type*) [NonUnitalCStarAlgebra A] :
    A →⋆ₙₐ[ℂ] CStarMatrix (Fin m) (Fin m) A where
  toFun a := singleCStarMat j j a
  map_smul' c a := by
    ext r s; simp only [singleCStarMat_apply, CStarMatrix.smul_apply]; split_ifs <;> simp
  map_zero' := by ext r s; simp [singleCStarMat_apply]
  map_add' a b := by
    ext r s; simp only [singleCStarMat_apply, CStarMatrix.add_apply]; split_ifs <;> simp
  map_mul' a b := by
    ext r s; rw [CStarMatrix.mul_apply, singleCStarMat_apply]
    by_cases hr : r = j <;> by_cases hs : s = j
    · subst hr; subst hs
      rw [Finset.sum_eq_single s]
      · simp [singleCStarMat_apply]
      · intro k _ hk; simp [singleCStarMat_apply, hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hr, hs, and_false, ↓reduceIte]
      exact (Finset.sum_eq_zero fun k _ ↦ by simp [singleCStarMat_apply, hs]).symm
    · simp only [hr, false_and, ↓reduceIte]
      exact (Finset.sum_eq_zero fun k _ ↦ by simp [singleCStarMat_apply, hr]).symm
    · simp only [hr, false_and, ↓reduceIte]
      exact (Finset.sum_eq_zero fun k _ ↦ by simp [singleCStarMat_apply, hr]).symm
  map_star' a := by
    ext r s; rw [CStarMatrix.star_apply, singleCStarMat_apply, singleCStarMat_apply]
    by_cases hr : r = j <;> by_cases hs : s = j <;> simp [hr, hs]

/-- Every single-entry matrix unit $E_{i,j}(a) \in M_m(A)$ has $C^*$-norm equal to `‖a‖`. -/
lemma norm_singleCStarMat {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {m : ℕ} (i j : Fin m) (a : A) :
    ‖singleCStarMat i j a‖ = ‖a‖ := by
  have hmul : star (singleCStarMat i j a) * singleCStarMat i j a =
      diagSingleHom j A (star a * a) := by
    ext r s; rw [CStarMatrix.mul_apply]
    change ∑ k : Fin m, star (singleCStarMat i j a k r) * singleCStarMat i j a k s =
      singleCStarMat j j (star a * a) r s
    rw [singleCStarMat_apply]
    by_cases hr : r = j <;> by_cases hs : s = j
    · subst hr; subst hs
      rw [Finset.sum_eq_single i]
      · simp [singleCStarMat_apply]
      · intro k _ hk; simp [singleCStarMat_apply, hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hr, hs, and_false, ↓reduceIte]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [singleCStarMat_apply, hs]
    · simp only [hr, false_and, ↓reduceIte]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [singleCStarMat_apply, hr]
    · simp only [hr, false_and, ↓reduceIte]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [singleCStarMat_apply, hr]
  have hinj : Function.Injective (diagSingleHom j A) := fun x y hxy ↦ by
    have h := congrFun (congrFun hxy j) j
    simpa [diagSingleHom, singleCStarMat_apply] using h
  have hsq : ‖singleCStarMat i j a‖ * ‖singleCStarMat i j a‖ = ‖a‖ * ‖a‖ := by
    rw [← CStarRing.norm_star_mul_self, hmul, NonUnitalStarAlgHom.norm_map _ hinj,
      CStarRing.norm_star_mul_self]
  nlinarith [norm_nonneg (singleCStarMat i j a), norm_nonneg a]

/-- The $C^*$-matrix norm is bounded by the $\ell^1$ sum of entry norms. -/
lemma norm_cstarMatrix_le_sum {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {m : ℕ} (M : CStarMatrix (Fin m) (Fin m) A) :
    ‖M‖ ≤ ∑ i : Fin m, ∑ j : Fin m, ‖M i j‖ := by
  have hdecomp : M = ∑ i : Fin m, ∑ j : Fin m, singleCStarMat i j (M i j) := by
    ext r s
    have hsum : ∀ (f : Fin m → CStarMatrix (Fin m) (Fin m) A),
        (∑ k : Fin m, f k) r s = ∑ k : Fin m, f k r s := fun f ↦ by
      induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
      | empty => simp
      | cons a t ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact congrArg (f a r s + ·) ih
    rw [hsum]
    simp_rw [hsum]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single s]
      · simp [singleCStarMat_apply]
      · intro j _ hjs; simp [singleCStarMat_apply, hjs.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro i _ hir
      exact Finset.sum_eq_zero fun j _ ↦ by simp [singleCStarMat_apply, hir.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  conv_lhs => rw [hdecomp]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  exact (norm_singleCStarMat i j (M i j)).le

end MatrixNormHelpers

/-! ### Finitely Supported Matrices `FinMat A` -/

section FinMatSection

/-- Finitely supported $\mathbb{N} \times \mathbb{N}$ matrices over a non-unital $C^*$-algebra `A`,
equipped with the inductive $C^*$-norm from finite matrix corners `CStarMatrix (Fin n) (Fin n) A`.
-/
structure FinMat (A : Type*) [NonUnitalCStarAlgebra A] where
  /-- Underlying finitely supported entry function `(ℕ × ℕ) →₀ A`. -/
  toFinsupp : (ℕ × ℕ) →₀ A

namespace FinMat

noncomputable section

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- Two finitely supported matrices are equal if all their entries coincide. -/
@[ext]
lemma ext {X Y : FinMat A} (h : ∀ i j, X.toFinsupp (i, j) = Y.toFinsupp (i, j)) : X = Y := by
  cases X; cases Y; congr 1; ext ⟨i, j⟩; exact h i j

/-- Strict upper bound on all indices occurring in the support of `X`. -/
@[expose] def bound (X : FinMat A) : ℕ :=
  X.toFinsupp.support.sup fun p ↦ max p.1 p.2 + 1

/-- Any nonzero entry of `X` has both row and column indices strictly below `X.bound`. -/
lemma lt_bound_of_ne_zero {X : FinMat A} {i j : ℕ} (h : X.toFinsupp (i, j) ≠ 0) :
    i < X.bound ∧ j < X.bound := by
  have hmem : (i, j) ∈ X.toFinsupp.support := Finsupp.mem_support_iff.mpr h
  have hle : max i j + 1 ≤ X.bound := Finset.le_sup (f := fun p : ℕ × ℕ ↦ max p.1 p.2 + 1) hmem
  exact ⟨by omega, by omega⟩

/-- Entries of `X` outside the $n \times n$ block vanish whenever `X.bound ≤ n`. -/
lemma eq_zero_of_bound_le {X : FinMat A} {n : ℕ} (hn : X.bound ≤ n) {i j : ℕ}
    (h : ¬ (i < n ∧ j < n)) : X.toFinsupp (i, j) = 0 := by
  by_contra hne
  have hlt := lt_bound_of_ne_zero hne
  exact h ⟨lt_of_lt_of_le hlt.1 hn, lt_of_lt_of_le hlt.2 hn⟩

/-- Restrict `X : FinMat A` to its upper-left $n \times n$ block in `CStarMatrix (Fin n) (Fin n) A`.
-/
@[expose] def toMatrix (n : ℕ) (X : FinMat A) : CStarMatrix (Fin n) (Fin n) A :=
  CStarMatrix.ofMatrix <| Matrix.of fun i j ↦ X.toFinsupp (i.val, j.val)

/-- Entrywise evaluation of `FinMat.toMatrix`. -/
@[simp]
lemma toMatrix_apply (n : ℕ) (X : FinMat A) (i j : Fin n) :
    X.toMatrix n i j = X.toFinsupp (i.val, j.val) := rfl

/-- Embed a finite matrix $M \in M_n(A)$ into `FinMat A` by zero-padding. -/
@[expose] def ofMatrix (n : ℕ) (M : CStarMatrix (Fin n) (Fin n) A) : FinMat A :=
  ⟨Finsupp.onFinset (Finset.range n ×ˢ Finset.range n)
    (fun p ↦ if h : p.1 < n ∧ p.2 < n then M ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ else 0)
    (fun p hp ↦ by
      by_contra hmem
      have hnot : ¬ (p.1 < n ∧ p.2 < n) := fun h ↦
        hmem (Finset.mem_product.mpr ⟨Finset.mem_range.mpr h.1, Finset.mem_range.mpr h.2⟩)
      exact hp (by simp [hnot]))⟩

/-- Entrywise evaluation of `FinMat.ofMatrix`. -/
@[simp]
lemma ofMatrix_apply (n : ℕ) (M : CStarMatrix (Fin n) (Fin n) A) (i j : ℕ) :
    (ofMatrix n M).toFinsupp (i, j) =
      if h : i < n ∧ j < n then M ⟨i, h.1⟩ ⟨j, h.2⟩ else 0 := rfl

/-- A matrix embedded from $M_n(A)$ has support bound at most `n`. -/
lemma bound_ofMatrix_le (n : ℕ) (M : CStarMatrix (Fin n) (Fin n) A) :
    (ofMatrix n M).bound ≤ n := by
  refine Finset.sup_le fun p hp ↦ ?_
  have hne := Finsupp.mem_support_iff.mp hp
  rw [ofMatrix_apply] at hne
  by_cases h : p.1 < n ∧ p.2 < n
  · omega
  · exact (hne (by simp [h])).elim

/-- Extracting the $n \times n$ block of `ofMatrix n M` recovers `M`. -/
@[simp]
lemma toMatrix_ofMatrix (n : ℕ) (M : CStarMatrix (Fin n) (Fin n) A) :
    (ofMatrix n M).toMatrix n = M := by
  ext i j; simp [i.isLt, j.isLt]

/-- Embedding the $n \times n$ block of `X` recovers `X` whenever `X.bound ≤ n`. -/
lemma ofMatrix_toMatrix {X : FinMat A} {n : ℕ} (hn : X.bound ≤ n) :
    ofMatrix n (X.toMatrix n) = X := by
  ext i j
  rw [ofMatrix_apply]
  by_cases h : i < n ∧ j < n
  · simp [h]
  · simp [h, eq_zero_of_bound_le hn h]

/-- Two matrices with support bound at most `n` are equal if their $n \times n$ blocks agree. -/
lemma eq_of_toMatrix_eq {X Y : FinMat A} {n : ℕ} (hX : X.bound ≤ n) (hY : Y.bound ≤ n)
    (h : X.toMatrix n = Y.toMatrix n) : X = Y := by
  rw [← ofMatrix_toMatrix hX, ← ofMatrix_toMatrix hY, h]

/-- For `X.bound ≤ m ≤ n`, the $n \times n$ block of `X` is the zero-padding of its $m \times m$
block. -/
lemma toMatrix_eq_padZero {X : FinMat A} {m n : ℕ} (hm : X.bound ≤ m) (hmn : m ≤ n) :
    X.toMatrix n = padZeroHom hmn A (X.toMatrix m) := by
  ext i j
  rw [toMatrix_apply, padZeroHom_apply]
  by_cases hi : i.val < m <;> by_cases hj : j.val < m
  · simp [hi, hj]
  · have hnot : ¬ (i.val < m ∧ j.val < m) := fun h ↦ hj h.2
    simp [hi, hj, eq_zero_of_bound_le hm hnot]
  · have hnot : ¬ (i.val < m ∧ j.val < m) := fun h ↦ hi h.1
    simp [hi, eq_zero_of_bound_le hm hnot]
  · have hnot : ¬ (i.val < m ∧ j.val < m) := fun h ↦ hi h.1
    simp [hi, eq_zero_of_bound_le hm hnot]

/-- Zero matrix in `FinMat A`. -/
instance instZero : Zero (FinMat A) := ⟨⟨0⟩⟩

/-- Entrywise addition on `FinMat A`. -/
instance instAdd : Add (FinMat A) := ⟨fun X Y ↦ ⟨X.toFinsupp + Y.toFinsupp⟩⟩

/-- Entrywise negation on `FinMat A`. -/
instance instNeg : Neg (FinMat A) := ⟨fun X ↦ ⟨-X.toFinsupp⟩⟩

/-- Entrywise subtraction on `FinMat A`. -/
instance instSub : Sub (FinMat A) := ⟨fun X Y ↦ ⟨X.toFinsupp - Y.toFinsupp⟩⟩

/-- Entrywise complex scalar multiplication on `FinMat A`. -/
instance instSMulComplex : SMul ℂ (FinMat A) := ⟨fun c X ↦ ⟨c • X.toFinsupp⟩⟩

/-- Conjugate-transpose involution on `FinMat A`. -/
instance instStar : Star (FinMat A) where
  star X :=
    ⟨Finsupp.onFinset (X.toFinsupp.support.image Prod.swap)
      (fun p ↦ star (X.toFinsupp (p.2, p.1)))
      (fun p hp ↦ by
        refine Finset.mem_image.mpr ⟨(p.2, p.1), Finsupp.mem_support_iff.mpr ?_, rfl⟩
        intro h0; exact hp (by simp [h0]))⟩

/-- Matrix multiplication on `FinMat A`, computed in a common enclosing finite block. -/
instance instMul : Mul (FinMat A) where
  mul X Y :=
    let N := max X.bound Y.bound
    ofMatrix N (X.toMatrix N * Y.toMatrix N)

/-- The zero matrix in `FinMat A` has underlying finitely supported function `0`. -/
@[simp] lemma zero_toFinsupp : (0 : FinMat A).toFinsupp = 0 := rfl

/-- Underlying finitely supported function of a sum in `FinMat A`. -/
@[simp] lemma add_toFinsupp (X Y : FinMat A) :
    (X + Y).toFinsupp = X.toFinsupp + Y.toFinsupp := rfl

/-- Underlying finitely supported function of a negation in `FinMat A`. -/
@[simp] lemma neg_toFinsupp (X : FinMat A) : (-X).toFinsupp = -X.toFinsupp := rfl

/-- Underlying finitely supported function of a difference in `FinMat A`. -/
@[simp] lemma sub_toFinsupp (X Y : FinMat A) :
    (X - Y).toFinsupp = X.toFinsupp - Y.toFinsupp := rfl

/-- Underlying finitely supported function of a complex scalar multiple in `FinMat A`. -/
@[simp] lemma smul_toFinsupp (c : ℂ) (X : FinMat A) :
    (c • X).toFinsupp = c • X.toFinsupp := rfl

/-- Entrywise formula for the conjugate-transpose involution on `FinMat A`. -/
@[simp] lemma star_toFinsupp_apply (X : FinMat A) (i j : ℕ) :
    (star X).toFinsupp (i, j) = star (X.toFinsupp (j, i)) := rfl

/-- The support bound of the zero matrix is `0`. -/
lemma bound_zero : (0 : FinMat A).bound = 0 := by simp [bound]

/-- The support bound of a sum is at most the maximum of the summands' bounds. -/
lemma bound_add_le (X Y : FinMat A) : (X + Y).bound ≤ max X.bound Y.bound := by
  refine Finset.sup_le fun p hp ↦ ?_
  have hne := Finsupp.mem_support_iff.mp hp
  rw [add_toFinsupp, add_apply] at hne
  by_cases hX : X.toFinsupp p = 0
  · rw [hX, zero_add] at hne
    have hlt := lt_bound_of_ne_zero hne; omega
  · have hlt := lt_bound_of_ne_zero hX; omega

/-- Negation preserves the support bound. -/
lemma bound_neg (X : FinMat A) : (-X).bound = X.bound := by
  simp only [bound, neg_toFinsupp, Finsupp.support_neg]

/-- Complex scalar multiplication does not increase the support bound. -/
lemma bound_smul_le (c : ℂ) (X : FinMat A) : (c • X).bound ≤ X.bound := by
  refine Finset.sup_le fun p hp ↦ ?_
  have hne := Finsupp.mem_support_iff.mp hp
  rw [smul_toFinsupp, smul_apply] at hne
  have hX : X.toFinsupp p ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have hlt := lt_bound_of_ne_zero hX; omega

/-- The conjugate-transpose does not increase the support bound. -/
lemma bound_star (X : FinMat A) : (star X).bound ≤ X.bound := by
  refine Finset.sup_le fun p hp ↦ ?_
  have hne := Finsupp.mem_support_iff.mp hp
  rw [star_toFinsupp_apply] at hne
  have hX : X.toFinsupp (p.2, p.1) ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have hlt := lt_bound_of_ne_zero hX; omega

/-- The support bound of a product is at most the maximum of the factors' bounds. -/
lemma bound_mul_le (X Y : FinMat A) : (X * Y).bound ≤ max X.bound Y.bound :=
  bound_ofMatrix_le _ _

/-- The $n \times n$ block of `0` is `0`. -/
@[simp] lemma toMatrix_zero (n : ℕ) : (0 : FinMat A).toMatrix n = 0 := by ext i j; rfl

/-- Extracting the $n \times n$ block preserves addition. -/
@[simp] lemma toMatrix_add (n : ℕ) (X Y : FinMat A) :
    (X + Y).toMatrix n = X.toMatrix n + Y.toMatrix n := by ext i j; rfl

/-- Extracting the $n \times n$ block preserves negation. -/
@[simp] lemma toMatrix_neg (n : ℕ) (X : FinMat A) :
    (-X).toMatrix n = -X.toMatrix n := by ext i j; rfl

/-- Extracting the $n \times n$ block preserves subtraction. -/
@[simp] lemma toMatrix_sub (n : ℕ) (X Y : FinMat A) :
    (X - Y).toMatrix n = X.toMatrix n - Y.toMatrix n := by ext i j; rfl

/-- Extracting the $n \times n$ block preserves complex scalar multiplication. -/
@[simp] lemma toMatrix_smul (n : ℕ) (c : ℂ) (X : FinMat A) :
    (c • X).toMatrix n = c • X.toMatrix n := by ext i j; rfl

/-- Extracting the $n \times n$ block preserves the $*$-involution. -/
@[simp] lemma toMatrix_star (n : ℕ) (X : FinMat A) :
    (star X).toMatrix n = star (X.toMatrix n) := by
  ext i j; simp [CStarMatrix.star_apply]

/-- Extracting the $n \times n$ block preserves multiplication once `n` exceeds both support bounds.
-/
lemma toMatrix_mul {X Y : FinMat A} {n : ℕ} (hX : X.bound ≤ n) (hY : Y.bound ≤ n) :
    (X * Y).toMatrix n = X.toMatrix n * Y.toMatrix n := by
  set N := max X.bound Y.bound
  have hNn : N ≤ n := max_le hX hY
  have h1 : (X * Y).toMatrix n = padZeroHom hNn A ((X * Y).toMatrix N) :=
    toMatrix_eq_padZero (bound_mul_le X Y) hNn
  have h2 : (X * Y).toMatrix N = X.toMatrix N * Y.toMatrix N := toMatrix_ofMatrix N _
  rw [h1, h2, map_mul, ← toMatrix_eq_padZero (le_max_left _ _) hNn,
    ← toMatrix_eq_padZero (le_max_right _ _) hNn]

/-- Additive commutative group structure on `FinMat A`. -/
instance instAddCommGroup : AddCommGroup (FinMat A) where
  add_assoc X Y Z := by ext i j; exact add_assoc _ _ _
  zero_add X := by ext i j; exact zero_add _
  add_zero X := by ext i j; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel X := by ext i j; exact neg_add_cancel _
  add_comm X Y := by ext i j; exact add_comm _ _
  sub_eq_add_neg X Y := by ext i j; exact sub_eq_add_neg _ _

/-- Complex vector space structure on `FinMat A`. -/
instance instModuleComplex : Module ℂ (FinMat A) where
  one_smul X := by ext i j; exact one_smul ℂ _
  mul_smul c₁ c₂ X := by ext i j; exact mul_smul c₁ c₂ _
  smul_zero c := by ext i j; exact smul_zero c
  smul_add c X Y := by ext i j; exact smul_add c _ _
  add_smul c₁ c₂ X := by ext i j; exact add_smul c₁ c₂ _
  zero_smul X := by ext i j; exact zero_smul ℂ _

/-- Non-unital ring structure on `FinMat A`. -/
instance instNonUnitalRing : NonUnitalRing (FinMat A) where
  left_distrib X Y Z := by
    let N := max X.bound (max Y.bound Z.bound)
    refine eq_of_toMatrix_eq (n := N)
      ((bound_mul_le _ _).trans (max_le (le_max_left _ _)
        ((bound_add_le _ _).trans (le_max_right _ _))))
      ((bound_add_le _ _).trans (max_le
        ((bound_mul_le _ _).trans (max_le (le_max_left _ _)
          ((le_max_left _ _).trans (le_max_right _ _))))
        ((bound_mul_le _ _).trans (max_le (le_max_left _ _)
          ((le_max_right _ _).trans (le_max_right _ _)))))) ?_
    rw [toMatrix_mul (le_max_left _ _) ((bound_add_le _ _).trans (le_max_right _ _)),
      toMatrix_add, toMatrix_add,
      toMatrix_mul (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)),
      toMatrix_mul (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _)), mul_add]
  right_distrib X Y Z := by
    let N := max (max X.bound Y.bound) Z.bound
    refine eq_of_toMatrix_eq (n := N)
      ((bound_mul_le _ _).trans (max_le
        ((bound_add_le _ _).trans (le_max_left _ _)) (le_max_right _ _)))
      ((bound_add_le _ _).trans (max_le
        ((bound_mul_le _ _).trans (max_le
          ((le_max_left _ _).trans (le_max_left _ _)) (le_max_right _ _)))
        ((bound_mul_le _ _).trans (max_le
          ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _))))) ?_
    rw [toMatrix_mul ((bound_add_le _ _).trans (le_max_left _ _)) (le_max_right _ _),
      toMatrix_add, toMatrix_add,
      toMatrix_mul ((le_max_left _ _).trans (le_max_left _ _)) (le_max_right _ _),
      toMatrix_mul ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _), add_mul]
  zero_mul X := by
    refine eq_of_toMatrix_eq (n := X.bound)
      ((bound_mul_le _ _).trans (max_le (Nat.zero_le _) le_rfl)) (Nat.zero_le _) ?_
    rw [toMatrix_mul (Nat.zero_le _) le_rfl, toMatrix_zero, zero_mul]
  mul_zero X := by
    refine eq_of_toMatrix_eq (n := X.bound)
      ((bound_mul_le _ _).trans (max_le le_rfl (Nat.zero_le _))) (Nat.zero_le _) ?_
    rw [toMatrix_mul le_rfl (Nat.zero_le _), toMatrix_zero, mul_zero]
  mul_assoc X Y Z := by
    let N := max (max X.bound Y.bound) Z.bound
    have hX : X.bound ≤ N := (le_max_left _ _).trans (le_max_left _ _)
    have hY : Y.bound ≤ N := (le_max_right _ _).trans (le_max_left _ _)
    have hZ : Z.bound ≤ N := le_max_right _ _
    have hXY : (X * Y).bound ≤ N := (bound_mul_le _ _).trans (max_le hX hY)
    have hYZ : (Y * Z).bound ≤ N := (bound_mul_le _ _).trans (max_le hY hZ)
    refine eq_of_toMatrix_eq (n := N)
      ((bound_mul_le _ _).trans (max_le hXY hZ))
      ((bound_mul_le _ _).trans (max_le hX hYZ)) ?_
    rw [toMatrix_mul hXY hZ, toMatrix_mul hX hY, toMatrix_mul hX hYZ, toMatrix_mul hY hZ,
      mul_assoc]

/-- Star ring structure on `FinMat A`. -/
instance instStarRing : StarRing (FinMat A) where
  star_involutive X := by ext i j; simp
  star_mul X Y := by
    let N := max X.bound Y.bound
    have hX : X.bound ≤ N := le_max_left _ _
    have hY : Y.bound ≤ N := le_max_right _ _
    refine eq_of_toMatrix_eq (n := N)
      ((bound_star _).trans (bound_mul_le _ _))
      ((bound_mul_le _ _).trans (max_le ((bound_star _).trans hY) ((bound_star _).trans hX))) ?_
    rw [toMatrix_star, toMatrix_mul hX hY,
      toMatrix_mul ((bound_star _).trans hY) ((bound_star _).trans hX),
      toMatrix_star, toMatrix_star, star_mul]
  star_add X Y := by ext i j; simp

/-- Left compatibility of complex scalar multiplication with multiplication on `FinMat A`. -/
@[expose] instance instIsScalarTowerComplex : IsScalarTower ℂ (FinMat A) (FinMat A) where
  smul_assoc c X Y := by
    change (c • X) * Y = c • (X * Y)
    let N := max X.bound Y.bound
    have hX : X.bound ≤ N := le_max_left _ _
    have hY : Y.bound ≤ N := le_max_right _ _
    refine eq_of_toMatrix_eq (n := N)
      ((bound_mul_le _ _).trans (max_le ((bound_smul_le _ _).trans hX) hY))
      ((bound_smul_le _ _).trans (bound_mul_le _ _)) ?_
    rw [toMatrix_mul ((bound_smul_le _ _).trans hX) hY, toMatrix_smul, toMatrix_smul,
      toMatrix_mul hX hY]
    ext i j
    rw [CStarMatrix.mul_apply, CStarMatrix.smul_apply, CStarMatrix.mul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [CStarMatrix.smul_apply, smul_mul_assoc]

/-- Right compatibility of complex scalar multiplication with multiplication on `FinMat A`. -/
@[expose] instance instSMulCommClassComplex : SMulCommClass ℂ (FinMat A) (FinMat A) where
  smul_comm c X Y := by
    change c • (X * Y) = X * (c • Y)
    let N := max X.bound Y.bound
    have hX : X.bound ≤ N := le_max_left _ _
    have hY : Y.bound ≤ N := le_max_right _ _
    refine eq_of_toMatrix_eq (n := N)
      ((bound_smul_le _ _).trans (bound_mul_le _ _))
      ((bound_mul_le _ _).trans (max_le hX ((bound_smul_le _ _).trans hY))) ?_
    rw [toMatrix_smul, toMatrix_mul hX ((bound_smul_le _ _).trans hY), toMatrix_smul,
      toMatrix_mul hX hY]
    ext i j
    rw [CStarMatrix.smul_apply, CStarMatrix.mul_apply, CStarMatrix.mul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [CStarMatrix.smul_apply, mul_smul_comm]

/-- Conjugate-linearity of the $*$-involution on `FinMat A`. -/
@[expose] instance instStarModuleComplex : StarModule ℂ (FinMat A) where
  star_smul c X := by ext i j; simp

/-- The inductive $C^*$-norm on `FinMat A`, using the canonical spectral order on `A`. -/
instance instNorm : Norm (FinMat A) where
  norm X :=
    let _ : PartialOrder A := CStarAlgebra.spectralOrder A
    let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    ‖X.toMatrix X.bound‖

private lemma norm_toMatrix_spectral {X : FinMat A} {n : ℕ} (hn : X.bound ≤ n) :
    (let _ : PartialOrder A := CStarAlgebra.spectralOrder A
     let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
     ‖X.toMatrix n‖) = ‖X‖ := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  change ‖X.toMatrix n‖ = ‖X.toMatrix X.bound‖
  rw [toMatrix_eq_padZero le_rfl hn, norm_padZeroHom]

/-- `NormedSpace.Core` witness certifying that the inductive norm on `FinMat A` is a complex
vector-space norm. -/
lemma normedSpaceCore : NormedSpace.Core ℂ (FinMat A) where
  norm_nonneg X := by
    let _ : PartialOrder A := CStarAlgebra.spectralOrder A
    let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    exact norm_nonneg (X.toMatrix X.bound)
  norm_eq_zero_iff {X} := by
    let _ : PartialOrder A := CStarAlgebra.spectralOrder A
    let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    change ‖X.toMatrix X.bound‖ = 0 ↔ X = 0
    rw [norm_eq_zero]
    constructor
    · intro h
      exact eq_of_toMatrix_eq le_rfl (Nat.zero_le _) (by simpa using h)
    · intro h; subst h; simp
  norm_smul c X := by
    let _ : PartialOrder A := CStarAlgebra.spectralOrder A
    let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    rw [← norm_toMatrix_spectral (bound_smul_le c X)]
    change ‖(c • X).toMatrix X.bound‖ = ‖c‖ * ‖X.toMatrix X.bound‖
    rw [toMatrix_smul, norm_smul]
  norm_triangle X Y := by
    let _ : PartialOrder A := CStarAlgebra.spectralOrder A
    let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    rw [← norm_toMatrix_spectral (bound_add_le X Y),
      ← norm_toMatrix_spectral (le_max_left X.bound Y.bound),
      ← norm_toMatrix_spectral (le_max_right X.bound Y.bound)]
    change ‖(X + Y).toMatrix (max X.bound Y.bound)‖ ≤
      ‖X.toMatrix (max X.bound Y.bound)‖ + ‖Y.toMatrix (max X.bound Y.bound)‖
    rw [toMatrix_add]
    exact norm_add_le _ _

/-- Normed additive commutative group structure on `FinMat A`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (FinMat A) :=
  NormedAddCommGroup.ofCore normedSpaceCore

/-- Complex normed space structure on `FinMat A`. -/
instance instNormedSpaceComplex : NormedSpace ℂ (FinMat A) :=
  NormedSpace.ofCore normedSpaceCore

/-- Non-unital normed ring structure on `FinMat A`. -/
instance instNonUnitalNormedRing : NonUnitalNormedRing (FinMat A) where
  dist_eq _ _ := rfl
  norm_mul_le X Y := by
    let _ : PartialOrder A := CStarAlgebra.spectralOrder A
    let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    rw [← norm_toMatrix_spectral (bound_mul_le X Y),
      ← norm_toMatrix_spectral (le_max_left X.bound Y.bound),
      ← norm_toMatrix_spectral (le_max_right X.bound Y.bound)]
    change ‖(X * Y).toMatrix (max X.bound Y.bound)‖ ≤
      ‖X.toMatrix (max X.bound Y.bound)‖ * ‖Y.toMatrix (max X.bound Y.bound)‖
    rw [toMatrix_mul (le_max_left _ _) (le_max_right _ _)]
    exact norm_mul_le _ _

/-- Isometric $*$-involution structure on `FinMat A`. -/
@[expose] instance instNormedStarGroup : NormedStarGroup (FinMat A) where
  norm_star_le X := by
    let _ : PartialOrder A := CStarAlgebra.spectralOrder A
    let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    rw [← norm_toMatrix_spectral (bound_star X)]
    change ‖(star X).toMatrix X.bound‖ ≤ ‖X.toMatrix X.bound‖
    rw [toMatrix_star, norm_star]

/-- $C^*$-ring structure on `FinMat A`. -/
@[expose] instance instCStarRing : CStarRing (FinMat A) where
  norm_mul_self_le X := by
    let _ : PartialOrder A := CStarAlgebra.spectralOrder A
    let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    rw [← norm_toMatrix_spectral ((bound_mul_le (star X) X).trans (max_le (bound_star X) le_rfl))]
    change ‖X.toMatrix X.bound‖ * ‖X.toMatrix X.bound‖ ≤ ‖(star X * X).toMatrix X.bound‖
    rw [toMatrix_mul (bound_star X) le_rfl, toMatrix_star, CStarRing.norm_star_mul_self]

/-- Matrix unit $E_{i,j}(a) \in \mathrm{FinMat}\, A$. -/
@[expose] def single (i j : ℕ) (a : A) : FinMat A :=
  ⟨Finsupp.single (i, j) a⟩

/-- Underlying finitely supported function of a matrix unit `single i j a`. -/
@[simp]
lemma single_toFinsupp (i j : ℕ) (a : A) :
    (single i j a).toFinsupp = Finsupp.single (i, j) a := rfl

/-- `FinMat A` is nontrivial whenever `A` is nontrivial. -/
@[expose] instance instNontrivial [Nontrivial A] : Nontrivial (FinMat A) :=
  Function.Injective.nontrivial (f := single 0 0) fun _ _ h ↦ by
    have h' := congrArg (fun X : FinMat A ↦ X.toFinsupp (0, 0)) h
    simpa using h'

/-- The matrix unit `single i j 0` is `0`. -/
lemma single_zero (i j : ℕ) : single i j (0 : A) = 0 := by ext r s; simp

/-- `single i j` is additive in the coefficient. -/
lemma single_add (i j : ℕ) (a b : A) : single i j (a + b) = single i j a + single i j b := by
  ext r s; simp [Finsupp.single_apply]

/-- `single i j` is complex-linear in the coefficient. -/
lemma single_smul (i j : ℕ) (c : ℂ) (a : A) : single i j (c • a) = c • single i j a := by
  ext r s; simp [Finsupp.single_apply]

/-- Adjoint of a matrix unit: $(E_{i,j}(a))^* = E_{j,i}(a^*)$. -/
lemma star_single (i j : ℕ) (a : A) : star (single i j a) = single j i (star a) := by
  ext r s; simp only [star_toFinsupp_apply, single_toFinsupp, Finsupp.single_apply]
  by_cases h : (r, s) = (j, i)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
  · have h' : (s, r) ≠ (i, j) := fun h1 ↦ h (Prod.ext (Prod.mk.inj h1).2 (Prod.mk.inj h1).1)
    simp only [h, h', ↓reduceIte, star_zero]

/-- Matrix-unit multiplication relation: $E_{i,j}(a) E_{k,l}(b) = \delta_{j,k} E_{i,l}(ab)$. -/
lemma single_mul_single (i j k l : ℕ) (a b : A) :
    single i j a * single k l b = if j = k then single i l (a * b) else 0 := by
  let N := max (max (max i j) (max k l) + 1) (max (single i j a).bound (single k l b).bound)
  have hi : i < N := by omega
  have hj : j < N := by omega
  have hk : k < N := by omega
  have hl : l < N := by omega
  have hb1 : (single i j a).bound ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hb2 : (single k l b).bound ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  have hb3 : (if j = k then single i l (a * b) else 0).bound ≤ N := by
    split_ifs
    · refine Finset.sup_le fun p hp ↦ ?_
      have hne := Finsupp.mem_support_iff.mp hp
      rw [single_toFinsupp, Finsupp.single_apply] at hne
      by_cases hp' : p = (i, l)
      · subst hp'; omega
      · exact (hne (ite_eq_right hp')).elim
    · rw [bound_zero]; exact Nat.zero_le _
  refine eq_of_toMatrix_eq ((bound_mul_le _ _).trans (max_le hb1 hb2)) hb3 ?_
  rw [toMatrix_mul hb1 hb2]
  ext r s
  rw [CStarMatrix.mul_apply, toMatrix_apply]
  simp only [toMatrix_apply, single_toFinsupp, Finsupp.single_apply]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, single_toFinsupp, Finsupp.single_apply]
    by_cases hri : r.val = i <;> by_cases hsl : s.val = l
    · have hpair : (r.val, s.val) = (i, l) := Prod.ext hri hsl
      simp only [hpair, ↓reduceIte]
      rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin N)]
      · simp [hri, hsl]
      · intro c _ hc
        have hcj : c.val ≠ j := fun h ↦ hc (Fin.ext h)
        simp [hcj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hpair : (r.val, s.val) ≠ (i, l) := fun h ↦ hsl (Prod.mk.inj h).2
      simp only [hpair, ↓reduceIte]
      exact Finset.sum_eq_zero fun c _ ↦ by simp [hsl]
    · have hpair : (r.val, s.val) ≠ (i, l) := fun h ↦ hri (Prod.mk.inj h).1
      simp only [hpair, ↓reduceIte]
      exact Finset.sum_eq_zero fun c _ ↦ by simp [hri]
    · have hpair : (r.val, s.val) ≠ (i, l) := fun h ↦ hri (Prod.mk.inj h).1
      simp only [hpair, ↓reduceIte]
      exact Finset.sum_eq_zero fun c _ ↦ by simp [hri]
  · simp only [hjk, ↓reduceIte, zero_toFinsupp, zero_apply]
    exact Finset.sum_eq_zero fun c _ ↦ by
      by_cases hc : c.val = j
      · have hck : c.val ≠ k := hc ▸ hjk
        simp [hck]
      · simp [hc]

/-- Decomposition of any `X : FinMat A` as a finite sum of matrix units over its support. -/
lemma sum_single (X : FinMat A) :
    X = ∑ p ∈ X.toFinsupp.support, single p.1 p.2 (X.toFinsupp p) := by
  ext i j
  have hsum : ∀ (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → FinMat A),
      (∑ p ∈ s, f p).toFinsupp (i, j) = ∑ p ∈ s, (f p).toFinsupp (i, j) := fun s f ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih => rw [Finset.sum_cons, Finset.sum_cons, add_toFinsupp, add_apply, ih]
  rw [hsum]
  by_cases hmem : (i, j) ∈ X.toFinsupp.support
  · rw [Finset.sum_eq_single (i, j)]
    · simp
    · intro p _ hp; simp [hp]
    · intro h; exact (h hmem).elim
  · rw [Finsupp.notMem_support_iff.mp hmem]
    symm
    exact Finset.sum_eq_zero fun p hp ↦ by
      have hne : p ≠ (i, j) := fun h ↦ hmem (h ▸ hp)
      simp [hne]

end

/-- `ofMatrix n` as an isometric `NonUnitalStarAlgHom` into `FinMat A`. -/
@[expose] noncomputable def ofMatrixHom (n : ℕ) (A : Type*) [NonUnitalCStarAlgebra A] :
    CStarMatrix (Fin n) (Fin n) A →⋆ₙₐ[ℂ] FinMat A where
  toFun := ofMatrix n
  map_smul' c M := eq_of_toMatrix_eq (bound_ofMatrix_le n _)
    ((bound_smul_le c _).trans (bound_ofMatrix_le n _)) (by simp)
  map_zero' := eq_of_toMatrix_eq (bound_ofMatrix_le n _) (Nat.zero_le _) (by simp)
  map_add' M₁ M₂ := eq_of_toMatrix_eq (bound_ofMatrix_le n _)
    ((bound_add_le _ _).trans (max_le (bound_ofMatrix_le n _) (bound_ofMatrix_le n _))) (by simp)
  map_mul' M₁ M₂ := eq_of_toMatrix_eq (bound_ofMatrix_le n _)
    ((bound_mul_le _ _).trans (max_le (bound_ofMatrix_le n _) (bound_ofMatrix_le n _)))
    (by rw [toMatrix_ofMatrix, toMatrix_mul (bound_ofMatrix_le n _) (bound_ofMatrix_le n _),
      toMatrix_ofMatrix, toMatrix_ofMatrix])
  map_star' M := eq_of_toMatrix_eq (bound_ofMatrix_le n _)
    ((bound_star _).trans (bound_ofMatrix_le n _)) (by simp)

/-- The finite-matrix embedding `ofMatrixHom n A` is injective. -/
lemma ofMatrixHom_injective (n : ℕ) (A : Type*) [NonUnitalCStarAlgebra A] :
    Function.Injective (ofMatrixHom n A) := fun M₁ M₂ h ↦ by
  have h' := congrArg (toMatrix n) h
  simpa [ofMatrixHom] using h'

/-- Every non-unital $*$-algebra homomorphism from `FinMat A` to a $C^*$-algebra `D` is
contractive. -/
lemma norm_map_le {A D : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]
    (φ : FinMat A →⋆ₙₐ[ℂ] D) (X : FinMat A) : ‖φ X‖ ≤ ‖X‖ := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let ψ : CStarMatrix (Fin X.bound) (Fin X.bound) A →⋆ₙₐ[ℂ] D :=
    φ.comp (ofMatrixHom X.bound A)
  have hX : ofMatrixHom X.bound A (X.toMatrix X.bound) = X := ofMatrix_toMatrix le_rfl
  calc ‖φ X‖ = ‖ψ (X.toMatrix X.bound)‖ := by congr 1; exact (congrArg φ hX).symm
    _ ≤ ‖X.toMatrix X.bound‖ := NonUnitalStarAlgHom.norm_apply_le ψ _
    _ = ‖X‖ := rfl

end FinMat

end FinMatSection

/-! ### Compact Stabilization `CompactStabilization A` -/

section CompactStabilizationSection

/-- The compact stabilization $\mathcal{K} \otimes A$ of a (possibly non-unital) complex
$C^*$-algebra `A`, defined as the completion of `FinMat A`. -/
abbrev CompactStabilization (A : Type*) [NonUnitalCStarAlgebra A] :=
  UniformSpace.Completion (FinMat A)

namespace CompactStabilization

/-- $C^*$-ring structure on `CompactStabilization A`, extended by continuity from `FinMat A`. -/
@[expose] noncomputable instance instCStarRing {A : Type*} [NonUnitalCStarAlgebra A] :
    CStarRing (CompactStabilization A) :=
  UniformSpace.Completion.cstarRing fun X ↦
    (CStarRing.norm_star_mul_self (x := X)).ge

/-- Non-unital $C^*$-algebra structure on `CompactStabilization A`. -/
noncomputable instance instNonUnitalCStarAlgebra {A : Type*} [NonUnitalCStarAlgebra A] :
    NonUnitalCStarAlgebra (CompactStabilization A) where

/-- Canonical isometric embedding `FinMat A →⋆ₙₐ[ℂ] CompactStabilization A` with dense range. -/
@[expose] noncomputable def ofFinMat (A : Type*) [NonUnitalCStarAlgebra A] :
    FinMat A →⋆ₙₐ[ℂ] CompactStabilization A where
  toFun X := (X : UniformSpace.Completion (FinMat A))
  map_smul' c X := UniformSpace.Completion.coe_smul c X
  map_zero' := UniformSpace.Completion.coe_zero
  map_add' X Y := UniformSpace.Completion.coe_add X Y
  map_mul' X Y := UniformSpace.Completion.coe_mul' X Y
  map_star' X := UniformSpace.Completion.coe_star X

/-- The embedding `ofFinMat A` preserves the $C^*$-norm. -/
@[simp]
lemma norm_ofFinMat {A : Type*} [NonUnitalCStarAlgebra A] (X : FinMat A) :
    ‖ofFinMat A X‖ = ‖X‖ :=
  UniformSpace.Completion.norm_coe X

/-- The canonical embedding `ofFinMat A` is injective. -/
lemma ofFinMat_injective (A : Type*) [NonUnitalCStarAlgebra A] :
    Function.Injective (ofFinMat A) := fun _ _ h ↦
  UniformSpace.Completion.coe_inj.mp h

/-- `CompactStabilization A` is nontrivial whenever `A` is nontrivial. -/
@[expose] instance instNontrivial {A : Type*} [NonUnitalCStarAlgebra A] [Nontrivial A] :
    Nontrivial (CompactStabilization A) :=
  (ofFinMat_injective A).nontrivial

/-- The image of `FinMat A` under `ofFinMat A` is dense in `CompactStabilization A`. -/
lemma denseRange_ofFinMat (A : Type*) [NonUnitalCStarAlgebra A] :
    DenseRange (ofFinMat A) :=
  UniformSpace.Completion.denseRange_coe

/-- Matrix unit $E_{i,j}(a) \in \mathrm{CompactStabilization}\, A$. -/
@[expose] noncomputable def single (A : Type*) [NonUnitalCStarAlgebra A] (i j : ℕ) (a : A) :
    CompactStabilization A :=
  ofFinMat A (FinMat.single i j a)

/-- The matrix unit `single A i j 0` is `0`. -/
lemma single_zero {A : Type*} [NonUnitalCStarAlgebra A] (i j : ℕ) : single A i j 0 = 0 := by
  simp [single, FinMat.single_zero]

/-- `single A i j` is additive in the coefficient. -/
lemma single_add {A : Type*} [NonUnitalCStarAlgebra A] (i j : ℕ) (a b : A) :
    single A i j (a + b) = single A i j a + single A i j b := by
  simp [single, FinMat.single_add]

/-- `single A i j` is complex-linear in the coefficient. -/
lemma single_smul {A : Type*} [NonUnitalCStarAlgebra A] (i j : ℕ) (c : ℂ) (a : A) :
    single A i j (c • a) = c • single A i j a := by
  simp [single, FinMat.single_smul]

/-- Adjoint of a matrix unit in `CompactStabilization A`: $(E_{i,j}(a))^* = E_{j,i}(a^*)$. -/
lemma star_single {A : Type*} [NonUnitalCStarAlgebra A] (i j : ℕ) (a : A) :
    star (single A i j a) = single A j i (star a) := by
  rw [single, ← map_star, FinMat.star_single, single]

/-- Matrix-unit multiplication relation in `CompactStabilization A`:
$E_{i,j}(a) E_{k,l}(b) = \delta_{j,k} E_{i,l}(ab)$. -/
lemma single_mul_single {A : Type*} [NonUnitalCStarAlgebra A] (i j k l : ℕ) (a b : A) :
    single A i j a * single A k l b = if j = k then single A i l (a * b) else 0 := by
  rw [single, single, ← map_mul, FinMat.single_mul_single]
  split_ifs <;> simp [single]

/-- Isometric finite-matrix corner embedding
$M_n(A) \hookrightarrow \mathrm{CompactStabilization}\, A$. -/
@[expose] noncomputable def cornerMat (A : Type*) [NonUnitalCStarAlgebra A] (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) A →⋆ₙₐ[ℂ] CompactStabilization A :=
  (ofFinMat A).comp (FinMat.ofMatrixHom n A)

/-- The finite-matrix corner embedding `cornerMat A n` is injective. -/
lemma cornerMat_injective (A : Type*) [NonUnitalCStarAlgebra A] (n : ℕ) :
    Function.Injective (cornerMat A n) :=
  (ofFinMat_injective A).comp (FinMat.ofMatrixHom_injective n A)

/-- The finite-matrix corner embedding `cornerMat A n` is an isometry. -/
lemma cornerMat_isometry (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (n : ℕ) : Isometry (cornerMat A n) :=
  NonUnitalStarAlgHom.isometry (cornerMat A n) (cornerMat_injective A n)

/-- Compatibility of `cornerMat` with the zero-padding embeddings `padZeroHom h A`. -/
lemma cornerMat_comp_padZeroHom {A : Type*} [NonUnitalCStarAlgebra A] {m n : ℕ} (h : m ≤ n) :
    (cornerMat A n).comp (padZeroHom h A) = cornerMat A m := by
  refine NonUnitalStarAlgHom.ext fun M ↦ ?_
  change ofFinMat A (FinMat.ofMatrix n (padZeroHom h A M)) = ofFinMat A (FinMat.ofMatrix m M)
  congr 1
  ext i j
  simp only [FinMat.ofMatrix_apply, padZeroHom_apply]
  by_cases hi : i < m <;> by_cases hj : j < m
  · have hin : i < n := lt_of_lt_of_le hi h
    have hjn : j < n := lt_of_lt_of_le hj h
    simp [hi, hj, hin, hjn]
  · by_cases h' : i < n ∧ j < n <;> simp [hi, hj, h']
  · by_cases h' : i < n ∧ j < n <;> simp [hi, h']
  · by_cases h' : i < n ∧ j < n <;> simp [hi, h']

/-- Upper-left corner inclusion $A \hookrightarrow \mathrm{CompactStabilization}\, A$,
sending $a \mapsto E_{0,0}(a)$. -/
@[expose] noncomputable def cornerToCompact (A : Type*) [NonUnitalCStarAlgebra A] :
    A →⋆ₙₐ[ℂ] CompactStabilization A :=
  (cornerMat A 1).comp (cornerInclusion A 1)

/-- The upper-left corner inclusion sends `a` to the matrix unit `single A 0 0 a`. -/
lemma cornerToCompact_apply {A : Type*} [NonUnitalCStarAlgebra A] (a : A) :
    cornerToCompact A a = single A 0 0 a := by
  change ofFinMat A (FinMat.ofMatrix 1 (cornerInclusion A 1 a)) = ofFinMat A (FinMat.single 0 0 a)
  congr 1
  ext i j
  simp only [FinMat.ofMatrix_apply, FinMat.single_toFinsupp, Finsupp.single_apply,
    cornerInclusion_apply]
  by_cases h : i < 1 ∧ j < 1
  · have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst hi; subst hj; simp
  · have hne : (i, j) ≠ (0, 0) := fun heq ↦ h (by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; omega)
    simp only [h, ↓reduceDIte, hne, ↓reduceIte]

/-- For every `n ≥ 1`, composing the finite corner inclusion `A ↪ M_n(A)` with `cornerMat A n`
recovers `cornerToCompact A`. -/
lemma cornerMat_comp_cornerInclusion {A : Type*} [NonUnitalCStarAlgebra A] (n : ℕ) [NeZero n] :
    (cornerMat A n).comp (cornerInclusion A n) = cornerToCompact A := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [cornerToCompact, ← cornerMat_comp_padZeroHom (A := A) hn, NonUnitalStarAlgHom.comp_assoc]
  congr 1
  refine NonUnitalStarAlgHom.ext fun a ↦ ?_
  ext i j
  simp only [NonUnitalStarAlgHom.comp_apply, padZeroHom_apply, cornerInclusion_apply]
  by_cases hi : i.val < 1 <;> by_cases hj : j.val < 1
  · have hi0 : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    have hj0 : j = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    subst hi0; subst hj0; simp
  · have hj0 : j ≠ 0 := fun h ↦ hj (by rw [h]; simp)
    simp [hi, hj, hj0]
  · have hi0 : i ≠ 0 := fun h ↦ hi (by rw [h]; simp)
    simp [hi, hi0]
  · have hi0 : i ≠ 0 := fun h ↦ hi (by rw [h]; simp)
    simp [hi, hi0]

/-- Universal extension of any `NonUnitalStarAlgHom` `φ : FinMat A →⋆ₙₐ[ℂ] D` to
`CompactStabilization A →⋆ₙₐ[ℂ] D`. -/
noncomputable def lift {A D : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]
    (φ : FinMat A →⋆ₙₐ[ℂ] D) : CompactStabilization A →⋆ₙₐ[ℂ] D := by
  have hlip : LipschitzWith 1 φ := LipschitzWith.of_dist_le_mul fun X Y ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact FinMat.norm_map_le φ (X - Y)
  have huc : UniformContinuous φ := hlip.uniformContinuous
  refine
    { toFun := UniformSpace.Completion.extension φ
      map_zero' := by
        change UniformSpace.Completion.extension φ ((0 : FinMat A) : CompactStabilization A) = 0
        rw [UniformSpace.Completion.extension_coe huc, map_zero]
      map_add' := fun x y ↦ by
        induction x, y using UniformSpace.Completion.induction_on₂ with
        | hp =>
          exact isClosed_eq
            (UniformSpace.Completion.continuous_extension.comp continuous_add)
            ((UniformSpace.Completion.continuous_extension.comp continuous_fst).add
              (UniformSpace.Completion.continuous_extension.comp continuous_snd))
        | ih X Y =>
          rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.extension_coe huc,
            UniformSpace.Completion.extension_coe huc, UniformSpace.Completion.extension_coe huc,
            map_add]
      map_smul' := fun c x ↦ by
        induction x using UniformSpace.Completion.induction_on with
        | hp =>
          exact isClosed_eq
            (UniformSpace.Completion.continuous_extension.comp (continuous_const_smul c))
            ((continuous_const_smul c).comp UniformSpace.Completion.continuous_extension)
        | ih X =>
          rw [← UniformSpace.Completion.coe_smul, UniformSpace.Completion.extension_coe huc,
            UniformSpace.Completion.extension_coe huc, map_smul]; rfl
      map_mul' := fun x y ↦ by
        induction x, y using UniformSpace.Completion.induction_on₂ with
        | hp =>
          exact isClosed_eq
            (UniformSpace.Completion.continuous_extension.comp continuous_mul)
            ((UniformSpace.Completion.continuous_extension.comp continuous_fst).mul
              (UniformSpace.Completion.continuous_extension.comp continuous_snd))
        | ih X Y =>
          rw [← UniformSpace.Completion.coe_mul', UniformSpace.Completion.extension_coe huc,
            UniformSpace.Completion.extension_coe huc, UniformSpace.Completion.extension_coe huc,
            map_mul]
      map_star' := fun x ↦ by
        induction x using UniformSpace.Completion.induction_on with
        | hp =>
          exact isClosed_eq
            (UniformSpace.Completion.continuous_extension.comp continuous_star)
            (continuous_star.comp UniformSpace.Completion.continuous_extension)
        | ih X =>
          rw [← UniformSpace.Completion.coe_star, UniformSpace.Completion.extension_coe huc,
            UniformSpace.Completion.extension_coe huc, map_star] }

/-- Evaluating `lift φ` on the dense subalgebra `FinMat A` recovers `φ`. -/
@[simp]
lemma lift_ofFinMat {A D : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]
    (φ : FinMat A →⋆ₙₐ[ℂ] D) (X : FinMat A) :
    lift φ (ofFinMat A X) = φ X := by
  have hlip : LipschitzWith 1 φ := LipschitzWith.of_dist_le_mul fun X Y ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact FinMat.norm_map_le φ (X - Y)
  exact UniformSpace.Completion.extension_coe hlip.uniformContinuous X

/-- Extensionality for non-unital $*$-algebra homomorphisms out of `CompactStabilization A`: two
homomorphisms agreeing on all matrix units `single A i j a` are equal. -/
lemma ext_hom {A D : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]
    {f g : CompactStabilization A →⋆ₙₐ[ℂ] D}
    (h : ∀ i j a, f (single A i j a) = g (single A i j a)) : f = g := by
  refine NonUnitalStarAlgHom.ext fun x ↦ ?_
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (map_continuous f) (map_continuous g)
  | ih X =>
    change f (ofFinMat A X) = g (ofFinMat A X)
    conv_lhs => rw [FinMat.sum_single X]
    conv_rhs => rw [FinMat.sum_single X]
    rw [map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ h p.1 p.2 (X.toFinsupp p)

/-- Entrywise application of `f : A →⋆ₙₐ[ℂ] B` on `FinMat A`. -/
@[expose]
noncomputable def finMatMap {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (f : A →⋆ₙₐ[ℂ] B) : FinMat A →⋆ₙₐ[ℂ] FinMat B where
  toFun X := ⟨Finsupp.mapRange f (map_zero f) X.toFinsupp⟩
  map_smul' c X := by ext i j; simp
  map_zero' := by ext i j; simp
  map_add' X Y := by ext i j; simp
  map_mul' X Y := by
    let N := max X.bound Y.bound
    have hbd : ∀ Z : FinMat A, (⟨Finsupp.mapRange f (map_zero f) Z.toFinsupp⟩ : FinMat B).bound ≤
        Z.bound := fun Z ↦ Finset.sup_le fun p hp ↦ by
      have hne := Finsupp.mem_support_iff.mp hp
      rw [Finsupp.mapRange_apply] at hne
      have hZ : Z.toFinsupp p ≠ 0 := fun h0 ↦ hne (by simp [h0])
      have hlt := FinMat.lt_bound_of_ne_zero hZ; omega
    have hX : X.bound ≤ N := le_max_left _ _
    have hY : Y.bound ≤ N := le_max_right _ _
    refine FinMat.eq_of_toMatrix_eq (n := N)
      ((hbd _).trans (FinMat.bound_mul_le X Y))
      ((FinMat.bound_mul_le _ _).trans (max_le ((hbd X).trans hX) ((hbd Y).trans hY))) ?_
    rw [FinMat.toMatrix_mul ((hbd X).trans hX) ((hbd Y).trans hY)]
    ext i j
    have hmul := congrFun (congrFun (FinMat.toMatrix_mul hX hY) i) j
    simp only [FinMat.toMatrix_apply, Finsupp.mapRange_apply] at hmul ⊢
    rw [hmul, CStarMatrix.mul_apply, CStarMatrix.mul_apply, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ map_mul f _ _
  map_star' X := by ext i j; simp [map_star]

/-- Functoriality of compact stabilization: `CompactStabilization.map f`. -/
noncomputable def map {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (f : A →⋆ₙₐ[ℂ] B) : CompactStabilization A →⋆ₙₐ[ℂ] CompactStabilization B :=
  lift ((ofFinMat B).comp (finMatMap f))

/-- Action of `CompactStabilization.map f` on a matrix unit `single A i j a`. -/
@[simp]
lemma map_single {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (f : A →⋆ₙₐ[ℂ] B) (i j : ℕ) (a : A) :
    map f (single A i j a) = single B i j (f a) := by
  rw [map, single, lift_ofFinMat]
  change ofFinMat B (finMatMap f (FinMat.single i j a)) = ofFinMat B (FinMat.single i j (f a))
  congr 1; ext r s
  simp only [finMatMap, NonUnitalStarAlgHom.coe_mk, FinMat.single_toFinsupp,
    Finsupp.mapRange_apply, Finsupp.single_apply]
  split_ifs <;> simp

/-- `CompactStabilization.map` preserves the identity homomorphism. -/
lemma map_id (A : Type*) [NonUnitalCStarAlgebra A] :
    map (NonUnitalStarAlgHom.id ℂ A) = NonUnitalStarAlgHom.id ℂ (CompactStabilization A) :=
  ext_hom fun i j a ↦ by simp

/-- `CompactStabilization.map` preserves composition of homomorphisms. -/
lemma map_comp {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [NonUnitalCStarAlgebra C] (g : B →⋆ₙₐ[ℂ] C) (f : A →⋆ₙₐ[ℂ] B) :
    map (g.comp f) = (map g).comp (map f) :=
  ext_hom fun i j a ↦ by simp

/-- Naturality of the upper-left corner inclusion `cornerToCompact` with respect to
`CompactStabilization.map`. -/
lemma map_comp_cornerToCompact {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (f : A →⋆ₙₐ[ℂ] B) :
    (map f).comp (cornerToCompact A) = (cornerToCompact B).comp f :=
  NonUnitalStarAlgHom.ext fun a ↦ by simp [cornerToCompact_apply]

end CompactStabilization

end CompactStabilizationSection

end CStarAlgebra
