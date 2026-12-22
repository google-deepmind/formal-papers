module

public import PaperLib.Combinatorics.Enumerative.CylindricPartition.LatticePath
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Matrix.Hessenberg.Defs

/-!
# Kreweras's Nonlinear-Boundary Lattice-Path Determinant

Develops truncated integer binomial coefficients `Int.posChoose`, their Pascal difference and
telescoping hockey-stick summation identities over `ℤ`, Kreweras's upper-Hessenberg matrix
`Combinatorics.krewerasMatrix`, and Kreweras's (1965) determinant formula enumerating both bounded
weakly increasing integer tuples and height-bounded East--North lattice paths on `ℤ × ℤ` between
arbitrary weakly increasing lower and upper boundaries.

## Main declarations

- `Int.posChoose`, `Int.posChoose_add_one_sub_posChoose`, `Int.sum_Icc_posChoose`,
  `Int.sum_Icc_posChoose_zero`: truncated integer binomial coefficients and their Pascal difference
  and interval hockey-stick identities.
- `Combinatorics.krewerasMatrix`, `Combinatorics.isUpperHessenberg_krewerasMatrix`,
  `Combinatorics.krewerasMatrix_subdiag_eq_one`, `Combinatorics.submatrix_castLE_krewerasMatrix`:
  Kreweras matrices, normalized upper-Hessenberg structure, and leading principal submatrices.
- `Combinatorics.BoundedMonotoneTuple`, `PaperLib.CylindricPartition.LatticePath.IsHeightBounded`,
  `Combinatorics.BoundedLatticePath`, `Combinatorics.boundedLatticePathEquivMonotone`:
  bounded monotone `n`-tuples, height-bounded East--North lattice paths, and their canonical
  bijection via East-step heights.
- `Combinatorics.card_boundedMonotoneTuple_eq_det_krewerasMatrix`,
  `Combinatorics.one_le_det_krewerasMatrix`,
  `Combinatorics.card_boundedLatticePath_eq_det_krewerasMatrix`: Kreweras's nonlinear-boundary
  lattice-path determinant theorem.
- `Combinatorics.det_krewerasMatrix_eq_zero_of_lt`,
  `Combinatorics.exists_not_monotone_lower_det_ne_card`,
  `Combinatorics.exists_not_le_det_eq_zero`: non-vacuity and hypothesis-sharpness witnesses.

## References

* Jishe Feng, *The Hessenberg matrices and Catalan and its generalized numbers*,
  arXiv:1810.09170 (2018) (source licensed under CC BY 4.0).
-/

public section

/-! ### Truncated Integer Binomial Coefficients and Hockey-Stick Identities -/

namespace Int

/-- Truncated integer binomial coefficient: equals `(n.toNat).choose (k.toNat)` when `0 ≤ n` and
`0 ≤ k`, and `0` whenever `n < 0` or `k < 0`. -/
@[expose] def posChoose (n k : ℤ) : ℤ :=
  if 0 ≤ n ∧ 0 ≤ k then (Nat.choose n.toNat k.toNat : ℤ) else 0

/-- Unfolding equation for `Int.posChoose`. -/
theorem posChoose_def (n k : ℤ) :
    Int.posChoose n k = if 0 ≤ n ∧ 0 ≤ k then (Nat.choose n.toNat k.toNat : ℤ) else 0 :=
  rfl

@[simp, grind =]
theorem posChoose_natCast_natCast (n k : ℕ) : Int.posChoose n k = Nat.choose n k := by
  simp [posChoose_def]

/-- `Int.posChoose n k` vanishes whenever `n < 0`. -/
theorem posChoose_of_neg_left {n : ℤ} (hn : n < 0) (k : ℤ) : Int.posChoose n k = 0 := by
  rw [posChoose_def, ite_eq_right_iff]; intro h; omega

/-- `Int.posChoose n k` vanishes whenever `k < 0`. -/
theorem posChoose_of_neg_right (n : ℤ) {k : ℤ} (hk : k < 0) : Int.posChoose n k = 0 := by
  rw [posChoose_def, ite_eq_right_iff]; intro h; omega

/-- `Int.posChoose n k` vanishes whenever `n < k`. -/
theorem posChoose_of_lt {n k : ℤ} (h : n < k) : Int.posChoose n k = 0 := by
  rw [posChoose_def]
  split_ifs with hnk
  · exact mod_cast Nat.choose_eq_zero_of_lt (by omega)
  · rfl

/-- For every non-negative integer `n`, `Int.posChoose n 0 = 1`. -/
theorem posChoose_zero_right {n : ℤ} (hn : 0 ≤ n) : Int.posChoose n 0 = 1 := by
  rw [posChoose_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hn, le_rfl⟩ h]; simp

/-- For every non-negative integer `n`, `Int.posChoose n n = 1`. -/
theorem posChoose_self {n : ℤ} (hn : 0 ≤ n) : Int.posChoose n n = 1 := by
  rw [posChoose_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hn, hn⟩ h]; simp

/-- For every non-negative integer `n`, `Int.posChoose n 1 = n`. -/
theorem posChoose_one_right {n : ℤ} (hn : 0 ≤ n) : Int.posChoose n 1 = n := by
  rw [posChoose_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hn, by omega⟩ h]
  simp [Int.toNat_of_nonneg hn]

/-- Truncated integer binomial coefficients are always non-negative. -/
theorem posChoose_nonneg (n k : ℤ) : 0 ≤ Int.posChoose n k := by
  rw [posChoose_def]
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

/-- Truncated Pascal difference identity: for all `n : ℤ` and `k : ℕ`,
`Int.posChoose (n + 1) (k + 1) - Int.posChoose n (k + 1) = Int.posChoose n k`. -/
theorem posChoose_add_one_sub_posChoose (n : ℤ) (k : ℕ) :
    Int.posChoose (n + 1) (k + 1) - Int.posChoose n (k + 1) = Int.posChoose n k := by
  rcases lt_trichotomy n (-1) with hlt | rfl | hgt
  · rw [posChoose_of_neg_left (by omega), posChoose_of_neg_left (by omega),
      posChoose_of_neg_left (by omega), sub_zero]
  · rw [show (-1 : ℤ) + 1 = 0 by omega, posChoose_of_lt (by omega),
      posChoose_of_neg_left (by omega), posChoose_of_neg_left (by omega), sub_zero]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, (m : ℤ) = n := ⟨n.toNat, Int.toNat_of_nonneg (by omega)⟩
    have h1 : ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; rfl
    have hk1 : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [h1, hk1, posChoose_natCast_natCast, posChoose_natCast_natCast, posChoose_natCast_natCast,
      Nat.choose_succ_succ, Nat.succ_eq_add_one, Nat.cast_add]
    omega

/-- Specialization of the truncated Pascal difference identity at `k = 0`: for every `n : ℤ`,
`Int.posChoose (n + 1) 1 - Int.posChoose n 1 = Int.posChoose n 0`. -/
theorem posChoose_add_one_sub_posChoose_zero (n : ℤ) :
    Int.posChoose (n + 1) 1 - Int.posChoose n 1 = Int.posChoose n 0 := by
  simpa using posChoose_add_one_sub_posChoose n 0

/-- Truncated hockey-stick identity over `Finset.Icc L U`: for `L ≤ U + 1`, `c : ℤ`, and `k : ℕ`,
summing `Int.posChoose (y - c) k` over `y ∈ Finset.Icc L U` yields
`Int.posChoose (U - c + 1) (k + 1) - Int.posChoose (L - c) (k + 1)`. -/
theorem sum_Icc_posChoose {L U : ℤ} (hLU : L ≤ U + 1) (c : ℤ) (k : ℕ) :
    ∑ y ∈ Finset.Icc L U, Int.posChoose (y - c) k =
      Int.posChoose (U - c + 1) (k + 1) - Int.posChoose (L - c) (k + 1) := by
  rw [Int.Icc_eq_finset_map, Finset.sum_map]
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply,
    ← posChoose_add_one_sub_posChoose _ k]
  have htel := Finset.sum_range_sub
    (fun i : ℕ ↦ Int.posChoose (L + (i : ℤ) - c) (k + 1)) (U + 1 - L).toNat
  have hstep : ∀ i : ℕ, L + ((i + 1 : ℕ) : ℤ) - c = L + (i : ℤ) - c + 1 := fun i ↦ by omega
  simp only [hstep] at htel
  rw [htel]
  have htop : L + ((U + 1 - L).toNat : ℤ) - c = U - c + 1 := by omega
  have hbot : L + ((0 : ℕ) : ℤ) - c = L - c := by omega
  rw [htop, hbot]

/-- Specialization of `Int.sum_Icc_posChoose` at `k = 0`. -/
theorem sum_Icc_posChoose_zero {L U : ℤ} (hLU : L ≤ U + 1) (c : ℤ) :
    ∑ y ∈ Finset.Icc L U, Int.posChoose (y - c) 0 =
      Int.posChoose (U - c + 1) 1 - Int.posChoose (L - c) 1 := by
  simpa using sum_Icc_posChoose hLU c 0

end Int

/-! ### Height-Bounded East--North Lattice Paths -/

namespace PaperLib.CylindricPartition.LatticePath

/-- An East--North lattice path from `(0, b 0)` to `(n, a (n - 1))` is height-bounded by `(a, b)`
if its `i`-th East step occurs at a `y`-coordinate in `[b i, a i]` for every `i : Fin n`. -/
@[expose] def IsHeightBounded {n : ℕ} (hn : 0 < n) (a b : Fin n → ℤ)
    (P : PaperLib.CylindricPartition.LatticePath (0, b ⟨0, hn⟩)
      ((n : ℤ), a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) : Prop :=
  ∀ i : Fin n, b i ≤ P.eastHeight ⟨i.val, by omega⟩ ∧ P.eastHeight ⟨i.val, by omega⟩ ≤ a i

/-- Unfolding equation for `PaperLib.CylindricPartition.LatticePath.IsHeightBounded`. -/
theorem isHeightBounded_def {n : ℕ} (hn : 0 < n) (a b : Fin n → ℤ)
    (P : PaperLib.CylindricPartition.LatticePath (0, b ⟨0, hn⟩)
      ((n : ℤ), a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) :
    P.IsHeightBounded hn a b =
      ∀ i : Fin n, b i ≤ P.eastHeight ⟨i.val, by omega⟩ ∧ P.eastHeight ⟨i.val, by omega⟩ ≤ a i :=
  rfl

@[simp, grind =]
theorem isHeightBounded_iff {n : ℕ} (hn : 0 < n) (a b : Fin n → ℤ)
    (P : PaperLib.CylindricPartition.LatticePath (0, b ⟨0, hn⟩)
      ((n : ℤ), a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) :
    P.IsHeightBounded hn a b ↔
      ∀ i : Fin n, b i ≤ P.eastHeight ⟨i.val, by omega⟩ ∧ P.eastHeight ⟨i.val, by omega⟩ ≤ a i :=
  Iff.rfl

/-- `IsHeightBounded hn a b` is decidable on finite East--North lattice paths. -/
instance instDecidablePredIsHeightBounded {n : ℕ} (hn : 0 < n) (a b : Fin n → ℤ) :
    DecidablePred (IsHeightBounded hn a b) := fun P ↦
  decidable_of_iff
    (∀ i : Fin n, b i ≤ P.eastHeight ⟨i.val, by omega⟩ ∧ P.eastHeight ⟨i.val, by omega⟩ ≤ a i)
    (isHeightBounded_iff hn a b P).symm

end PaperLib.CylindricPartition.LatticePath

/-! ### Kreweras Matrix, Bounded Monotone Tuples, and Bijection with Lattice Paths -/

namespace Combinatorics

section KrewerasMatrix

variable {n : ℕ}

/-- Kreweras's `n × n` integer matrix associated to upper and lower boundary sequences
`a, b : Fin n → ℤ`, with `(i, j)`-entry `Int.posChoose (a i - b j + 1) (j - i + 1)`. -/
@[expose] def krewerasMatrix (a b : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ Int.posChoose (a i - b j + 1) ((j : ℤ) - (i : ℤ) + 1)

/-- Unfolding equation for `Combinatorics.krewerasMatrix`. -/
theorem krewerasMatrix_def (a b : Fin n → ℤ) :
    krewerasMatrix a b =
      Matrix.of fun i j ↦ Int.posChoose (a i - b j + 1) ((j : ℤ) - (i : ℤ) + 1) :=
  rfl

@[simp, grind =]
theorem krewerasMatrix_apply (a b : Fin n → ℤ) (i j : Fin n) :
    krewerasMatrix a b i j = Int.posChoose (a i - b j + 1) ((j : ℤ) - (i : ℤ) + 1) :=
  rfl

/-- Every Kreweras matrix is upper Hessenberg (`M i j = 0` whenever `j + 1 < i`). -/
@[simp]
theorem isUpperHessenberg_krewerasMatrix (a b : Fin n → ℤ) :
    (krewerasMatrix a b).IsUpperHessenberg :=
  Matrix.isUpperHessenberg_fin_iff.mpr fun i j hij ↦ by
    rw [krewerasMatrix_apply]
    exact Int.posChoose_of_neg_right _ (by omega)

/-- When `a` is weakly increasing and `b i ≤ a i` for all `i`, every subdiagonal entry
`(i = j + 1)` of `krewerasMatrix a b` equals `1`. -/
theorem krewerasMatrix_subdiag_eq_one {a b : Fin n → ℤ} (ha : Monotone a) (hab : ∀ i, b i ≤ a i)
    {i j : Fin n} (hij : (i : ℕ) = (j : ℕ) + 1) :
    krewerasMatrix a b i j = 1 := by
  have hji : j ≤ i := Fin.le_def.mpr (by omega)
  have hai : b j ≤ a i := (hab j).trans (ha hji)
  rw [krewerasMatrix_apply, show (j : ℤ) - (i : ℤ) + 1 = 0 by omega]
  exact Int.posChoose_zero_right (by omega)

@[simp, grind =]
theorem submatrix_castLE_krewerasMatrix (a b : Fin n → ℤ) {k : ℕ} (hk : k ≤ n) :
    (krewerasMatrix a b).submatrix (Fin.castLE hk) (Fin.castLE hk) =
      krewerasMatrix (a ∘ Fin.castLE hk) (b ∘ Fin.castLE hk) := by
  ext i j; simp

end KrewerasMatrix

section BoundedCarriers

variable {n : ℕ}

/-- Weakly increasing integer `n`-tuples `y : Fin n → ℤ` satisfying `b i ≤ y i ≤ a i` for every
`i : Fin n`. -/
@[expose] def BoundedMonotoneTuple (a b : Fin n → ℤ) : Type :=
  {y : Fin n → ℤ // Monotone y ∧ ∀ i, b i ≤ y i ∧ y i ≤ a i}

/-- Explicit computable `Fintype` instance on `BoundedMonotoneTuple a b` realized by filtering the
finite box `∏ i, Finset.Icc (b i) (a i)` by `Monotone`. -/
instance instFintypeBoundedMonotoneTuple (a b : Fin n → ℤ) :
    Fintype (BoundedMonotoneTuple a b) :=
  Fintype.subtype
    ((Fintype.piFinset fun i ↦ Finset.Icc (b i) (a i)).filter fun y : Fin n → ℤ ↦ Monotone y)
    fun y ↦ by
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, and_comm]

/-- Type of height-bounded East--North lattice paths on `ℤ × ℤ` from `(0, b 0)` to
`(n, a (n - 1))`. -/
abbrev BoundedLatticePath (hn : 0 < n) (a b : Fin n → ℤ) : Type :=
  {P : PaperLib.CylindricPartition.LatticePath (0, b ⟨0, hn⟩)
    ((n : ℤ), a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) // P.IsHeightBounded hn a b}

/-- Canonical bijection between height-bounded East--North lattice paths from `(0, b 0)` to
`(n, a (n - 1))` and bounded monotone `n`-tuples `BoundedMonotoneTuple a b` when `a` and `b` are
weakly increasing with `b i ≤ a i`. -/
@[expose] def boundedLatticePathEquivMonotone (hn : 0 < n) {a b : Fin n → ℤ}
    (ha : Monotone a) (hb : Monotone b) (hab : ∀ i, b i ≤ a i) :
    BoundedLatticePath hn a b ≃ BoundedMonotoneTuple a b where
  toFun P := ⟨fun i ↦ P.val.eastHeight ⟨i.val, by omega⟩,
    fun i j hij ↦ P.val.eastHeight_mono (Fin.le_def.mpr hij), P.property⟩
  invFun y :=
    let hx : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
    let hy : b ⟨0, hn⟩ ≤ a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ :=
      (hab ⟨0, hn⟩).trans (ha (Fin.le_def.mpr (Nat.zero_le _)))
    let e := PaperLib.CylindricPartition.LatticePath.equivMonotone (A := (0, b ⟨0, hn⟩))
      (E := ((n : ℤ), a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) hx hy
    let f : {h : Fin ((n : ℤ) - 0).toNat → ℤ //
        Monotone h ∧ ∀ t, b ⟨0, hn⟩ ≤ h t ∧ h t ≤ a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩} :=
      ⟨fun t ↦ y.val ⟨t.val, by have := t.isLt; omega⟩,
        fun t₁ t₂ ht ↦ y.property.1 (Fin.le_def.mpr ht),
        fun t ↦ ⟨(hb (Fin.le_def.mpr (Nat.zero_le _))).trans
            (y.property.2 ⟨t.val, by have := t.isLt; omega⟩).1,
          (y.property.2 ⟨t.val, by have := t.isLt; omega⟩).2.trans
            (ha (Fin.le_def.mpr (by have := t.isLt; dsimp only; omega)))⟩⟩
    ⟨e.symm f, by
      rw [PaperLib.CylindricPartition.LatticePath.isHeightBounded_iff]
      intro i
      have hEq : (e.symm f).eastHeight ⟨i.val, by omega⟩ = y.val i := by
        rw [← PaperLib.CylindricPartition.LatticePath.equivMonotone_apply hx hy (e.symm f)]
        rw [Equiv.apply_symm_apply]
      rw [hEq]
      exact y.property.2 i⟩
  left_inv P := by
    apply Subtype.ext
    dsimp only
    set hx : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
    set hy : b ⟨0, hn⟩ ≤ a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ :=
      (hab ⟨0, hn⟩).trans (ha (Fin.le_def.mpr (Nat.zero_le _)))
    have hsub : (⟨fun t ↦ P.val.eastHeight ⟨t.val, by have := t.isLt; omega⟩,
        fun t₁ t₂ ht ↦ P.val.eastHeight_mono (Fin.le_def.mpr ht),
        fun t ↦ ⟨(hb (Fin.le_def.mpr (Nat.zero_le _))).trans
            (P.property ⟨t.val, by have := t.isLt; omega⟩).1,
          (P.property ⟨t.val, by have := t.isLt; omega⟩).2.trans
            (ha (Fin.le_def.mpr (by have := t.isLt; dsimp only; omega)))⟩⟩ :
        {h : Fin ((n : ℤ) - 0).toNat → ℤ //
          Monotone h ∧ ∀ t, b ⟨0, hn⟩ ≤ h t ∧ h t ≤ a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) =
        PaperLib.CylindricPartition.LatticePath.equivMonotone hx hy P.val := by
      apply Subtype.ext; funext t
      rw [PaperLib.CylindricPartition.LatticePath.equivMonotone_apply hx hy P.val t]
    rw [hsub, Equiv.symm_apply_apply]
  right_inv y := by
    apply Subtype.ext; funext i
    dsimp only
    set hx : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
    set hy : b ⟨0, hn⟩ ≤ a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ :=
      (hab ⟨0, hn⟩).trans (ha (Fin.le_def.mpr (Nat.zero_le _)))
    rw [← PaperLib.CylindricPartition.LatticePath.equivMonotone_apply hx hy _ ⟨i.val, by omega⟩]
    rw [Equiv.apply_symm_apply]

@[simp, grind =]
theorem boundedLatticePathEquivMonotone_apply (hn : 0 < n) {a b : Fin n → ℤ}
    (ha : Monotone a) (hb : Monotone b) (hab : ∀ i, b i ≤ a i)
    (P : BoundedLatticePath hn a b) (i : Fin n) :
    (boundedLatticePathEquivMonotone hn ha hb hab P).val i =
      P.val.eastHeight ⟨i.val, by omega⟩ :=
  rfl

end BoundedCarriers

/-! ### Kreweras's Determinant Theorem -/

section KrewerasDeterminant

private lemma det_updateRow_finset_sum {n : ℕ} {α : Type*} (M : Matrix (Fin n) (Fin n) ℤ)
    (i : Fin n) (s : Finset α) (f : α → Fin n → ℤ) :
    ∑ x ∈ s, (M.updateRow i (f x)).det = (M.updateRow i (∑ x ∈ s, f x)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact (Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ by simp).symm
  | insert x s hxs ih =>
    rw [Finset.sum_insert hxs, Finset.sum_insert hxs, Matrix.det_updateRow_add, ih]

private def stepMatrix {n : ℕ} (a b : Fin n → ℤ) (m : ℕ) (y : Fin m → ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦
    if hi : (i : ℕ) < m then
      Int.posChoose (y ⟨i.val, hi⟩ - b j) ((j : ℤ) - (i : ℤ))
    else
      Int.posChoose (a i - b j + 1) ((j : ℤ) - (i : ℤ) + 1)

private def prefixFinset {n : ℕ} (a b : Fin n → ℤ) (m : ℕ) (hm : m ≤ n) :
    Finset (Fin m → ℤ) :=
  (Fintype.piFinset fun i : Fin m ↦
    Finset.Icc (b (Fin.castLE hm i)) (a (Fin.castLE hm i))).filter fun y ↦ Monotone y

private lemma mem_prefixFinset_iff {n : ℕ} {a b : Fin n → ℤ} {m : ℕ} {hm : m ≤ n}
    {y : Fin m → ℤ} :
    y ∈ prefixFinset a b m hm ↔
      Monotone y ∧ ∀ i : Fin m, b (Fin.castLE hm i) ≤ y i ∧ y i ≤ a (Fin.castLE hm i) := by
  simp only [prefixFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, and_comm]

private lemma stepMatrix_zero {n : ℕ} (a b : Fin n → ℤ) (y : Fin 0 → ℤ) :
    stepMatrix a b 0 y = krewerasMatrix a b := by
  ext i j; simp [stepMatrix]

private lemma det_stepMatrix_full {n : ℕ} {a b y : Fin n → ℤ} (hy : ∀ i, b i ≤ y i) :
    (stepMatrix a b n y).det = 1 := by
  have htri : (stepMatrix a b n y).IsUpperTriangular := fun i j hij ↦ by
    change j < i at hij
    simp only [stepMatrix, Matrix.of_apply, i.isLt, ↓reduceDIte]
    exact Int.posChoose_of_neg_right _ (by have := Fin.lt_def.mp hij; omega)
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simp only [stepMatrix, Matrix.of_apply, i.isLt, ↓reduceDIte, Fin.eta, sub_self]
  exact Int.posChoose_zero_right (by have := hy i; omega)

private lemma stepMatrix_snoc_eq_updateRow {n : ℕ} (a b : Fin n → ℤ) {m : ℕ} (hm : m < n)
    (y : Fin m → ℤ) (z : ℤ) :
    stepMatrix a b (m + 1) (Fin.snoc y z) =
      (stepMatrix a b m y).updateRow ⟨m, hm⟩
        (fun j : Fin n ↦ Int.posChoose (z - b j) ((j : ℤ) - (m : ℤ))) := by
  ext i j
  by_cases him : i = ⟨m, hm⟩
  · subst him
    simp only [Matrix.updateRow_self, stepMatrix, Matrix.of_apply, Nat.lt_succ_self, ↓reduceDIte]
    have hlast : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
    rw [hlast, Fin.snoc_last]
  · rw [Matrix.updateRow_ne him]
    have hval_ne : (i : ℕ) ≠ m := fun h ↦ him (Fin.ext h)
    simp only [stepMatrix, Matrix.of_apply]
    by_cases hlt : (i : ℕ) < m
    · have hlt' : (i : ℕ) < m + 1 := by omega
      simp only [hlt, hlt', ↓reduceDIte]
      have hcast : (⟨i.val, hlt'⟩ : Fin (m + 1)) = Fin.castSucc ⟨i.val, hlt⟩ := rfl
      rw [hcast, Fin.snoc_castSucc]
    · have hnlt' : ¬ (i : ℕ) < m + 1 := by omega
      simp only [hlt, hnlt', ↓reduceDIte]

private lemma sum_det_stepMatrix_snoc {n : ℕ} {a b : Fin n → ℤ}
    (ha : Monotone a) (hb : Monotone b) (hab : ∀ i, b i ≤ a i)
    {m : ℕ} (hm : m < n) {y : Fin m → ℤ}
    (hy_bd : ∀ i : Fin m, b (Fin.castLE hm.le i) ≤ y i ∧ y i ≤ a (Fin.castLE hm.le i)) :
    let mFin : Fin n := ⟨m, hm⟩
    let L : ℤ := if hm0 : m = 0 then b mFin else max (y ⟨m - 1, by omega⟩) (b mFin)
    ∑ z ∈ Finset.Icc L (a mFin), (stepMatrix a b (m + 1) (Fin.snoc y z)).det =
      (stepMatrix a b m y).det := by
  intro mFin L
  let rowVec : ℤ → Fin n → ℤ := fun z j ↦ Int.posChoose (z - b j) ((j : ℤ) - (m : ℤ))
  have hupd : ∀ z, stepMatrix a b (m + 1) (Fin.snoc y z) =
      (stepMatrix a b m y).updateRow mFin (rowVec z) :=
    stepMatrix_snoc_eq_updateRow a b hm y
  simp only [hupd, det_updateRow_finset_sum]
  have hL_le : L ≤ a mFin := by
    dsimp only [L]
    split_ifs with hm0
    · exact hab mFin
    · refine max_le ?_ (hab mFin)
      have hprev := (hy_bd ⟨m - 1, by omega⟩).2
      exact hprev.trans (ha (Fin.le_def.mpr (by dsimp [mFin]; omega)))
  by_cases hm0 : m = 0
  · have hrow : (∑ z ∈ Finset.Icc L (a mFin), rowVec z) = stepMatrix a b m y mFin := by
      funext j
      rw [Finset.sum_apply]
      dsimp only [rowVec, L]
      simp only [hm0, ↓reduceDIte]
      have hjm : (j : ℤ) - (0 : ℕ) = ((j : ℕ) : ℤ) := by omega
      have hb_le_a : b mFin ≤ a mFin := hab mFin
      rw [hjm, Int.sum_Icc_posChoose (by omega) (b j) (j : ℕ)]
      have hbj : b mFin ≤ b j := hb (Fin.le_def.mpr (by dsimp [mFin]; omega))
      have hzero : Int.posChoose (b mFin - b j) ((j : ℤ) + 1) = 0 :=
        Int.posChoose_of_lt (by omega)
      rw [hzero, sub_zero]
      simp only [stepMatrix, Matrix.of_apply, mFin, hm0, lt_irrefl, ↓reduceDIte, CharP.cast_eq_zero,
        sub_zero]
    rw [hrow, Matrix.updateRow_eq_self]
  · let prevFin : Fin n := ⟨m - 1, by omega⟩
    have hne : mFin ≠ prevFin := by
      intro h; have := congrArg Fin.val h; dsimp [mFin, prevFin] at this; omega
    have hrow : (∑ z ∈ Finset.Icc L (a mFin), rowVec z) =
        stepMatrix a b m y mFin + (-1 : ℤ) • stepMatrix a b m y prevFin := by
      funext j
      rw [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, neg_one_smul, ← sub_eq_add_neg]
      simp only [stepMatrix, Matrix.of_apply]
      have hm_nlt : ¬ (mFin : ℕ) < m := lt_irrefl m
      have hprev_lt : (prevFin : ℕ) < m := by dsimp [prevFin]; omega
      simp only [hm_nlt, hprev_lt, ↓reduceDIte]
      rcases lt_trichotomy (j : ℕ) (m - 1) with hjlt | hjeq | hjgt
      · have hsum0 : ∑ z ∈ Finset.Icc L (a mFin), rowVec z j = 0 :=
          Finset.sum_eq_zero fun z _ ↦ Int.posChoose_of_neg_right _ (by omega)
        rw [hsum0, Int.posChoose_of_neg_right _ (by dsimp [mFin]; omega),
          Int.posChoose_of_neg_right _ (by dsimp [prevFin]; omega), sub_zero]
      · have hsum0 : ∑ z ∈ Finset.Icc L (a mFin), rowVec z j = 0 :=
          Finset.sum_eq_zero fun z _ ↦ Int.posChoose_of_neg_right _ (by omega)
        have hj_eq_prev : j = prevFin := Fin.ext hjeq
        rw [hsum0, hj_eq_prev]
        have h0a : (prevFin : ℤ) - (mFin : ℤ) + 1 = 0 := by dsimp [prevFin, mFin]; omega
        have h0b : (prevFin : ℤ) - (prevFin : ℤ) = 0 := sub_self _
        rw [h0a, h0b]
        have hab_prev : b prevFin ≤ a mFin :=
          (hab prevFin).trans (ha (Fin.le_def.mpr (by dsimp [prevFin, mFin]; omega)))
        have hy_prev : b prevFin ≤ y ⟨prevFin.val, hprev_lt⟩ := (hy_bd ⟨prevFin.val, hprev_lt⟩).1
        rw [Int.posChoose_zero_right (by omega), Int.posChoose_zero_right (by omega), sub_self]
      · set k : ℕ := (j : ℕ) - m
        have hjm : (j : ℤ) - (m : ℤ) = (k : ℤ) := by omega
        have hmFin_val : (mFin : ℤ) = (m : ℤ) := rfl
        dsimp only [rowVec]
        rw [hmFin_val, hjm, Int.sum_Icc_posChoose (by omega) (b j) k]
        have hk1b : (j : ℤ) - (prevFin : ℤ) = ((k : ℤ) + 1) := by dsimp [prevFin]; omega
        rw [hk1b]
        congr 1
        dsimp only [L]
        simp only [hm0, ↓reduceDIte]
        have hprev_eq : (⟨prevFin.val, hprev_lt⟩ : Fin m) = ⟨m - 1, by omega⟩ := rfl
        rw [hprev_eq]
        by_cases hmax : b mFin ≤ y ⟨m - 1, by omega⟩
        · rw [max_eq_left hmax]
        · rw [max_eq_right (le_of_not_ge hmax)]
          have hbj : b mFin ≤ b j := hb (Fin.le_def.mpr (by dsimp [mFin]; omega))
          rw [Int.posChoose_of_lt (by omega), Int.posChoose_of_lt (by omega)]
    rw [hrow, Matrix.det_updateRow_add_smul_self _ hne (-1)]

private lemma prefixFinset_succ_sum {n : ℕ} {a b : Fin n → ℤ}
    (ha : Monotone a) (hb : Monotone b) (hab : ∀ i, b i ≤ a i)
    {m : ℕ} (hm : m < n) :
    ∑ y' ∈ prefixFinset a b (m + 1) hm, (stepMatrix a b (m + 1) y').det =
      ∑ y ∈ prefixFinset a b m hm.le, (stepMatrix a b m y).det := by
  let mFin : Fin n := ⟨m, hm⟩
  let lowerOf (y : Fin m → ℤ) : ℤ :=
    if hm0 : m = 0 then b mFin else max (y ⟨m - 1, by omega⟩) (b mFin)
  have hsigma : ∑ y ∈ prefixFinset a b m hm.le,
      ∑ z ∈ Finset.Icc (lowerOf y) (a mFin), (stepMatrix a b (m + 1) (Fin.snoc y z)).det =
      ∑ y' ∈ prefixFinset a b (m + 1) hm, (stepMatrix a b (m + 1) y').det := by
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p ↦ Fin.snoc p.1 p.2)
      (fun y' ↦ ⟨Fin.init y', y' (Fin.last m)⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨y, z⟩ hp
      simp only [Finset.mem_sigma, mem_prefixFinset_iff, Finset.mem_Icc] at hp
      rcases hp with ⟨⟨hy_mono, hy_bd⟩, hzL, hzU⟩
      rw [mem_prefixFinset_iff]
      refine ⟨?_, ?_⟩
      · intro i j hij
        cases i using Fin.lastCases with
        | last =>
          have hj : j = Fin.last m := le_antisymm (Fin.le_last j) hij
          subst hj; exact le_rfl
        | cast i' =>
          cases j using Fin.lastCases with
          | last =>
            rw [Fin.snoc_castSucc, Fin.snoc_last]
            have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp (lt_of_le_of_lt (Nat.zero_le _) i'.isLt)
            dsimp only [lowerOf] at hzL
            simp only [hm0, ↓reduceDIte] at hzL
            exact (hy_mono (Fin.le_def.mpr (by have := i'.isLt; dsimp only; omega))).trans
              (le_of_max_le_left hzL)
          | cast j' =>
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hy_mono (Fin.castSucc_le_castSucc_iff.mp hij)
      · intro i
        cases i using Fin.lastCases with
        | last =>
          rw [Fin.snoc_last]
          have hlast_cast : Fin.castLE hm (Fin.last m) = mFin := rfl
          rw [hlast_cast]
          refine ⟨?_, hzU⟩
          dsimp only [lowerOf] at hzL
          split_ifs at hzL with hm0
          · exact hzL
          · exact le_of_max_le_right hzL
        | cast i' =>
          rw [Fin.snoc_castSucc]
          exact hy_bd i'
    · intro y' hy'
      rw [mem_prefixFinset_iff] at hy'
      rcases hy' with ⟨hy'_mono, hy'_bd⟩
      simp only [Finset.mem_sigma, mem_prefixFinset_iff, Finset.mem_Icc]
      refine ⟨⟨fun i j hij ↦ hy'_mono (Fin.castSucc_le_castSucc_iff.mpr hij),
        fun i ↦ hy'_bd i.castSucc⟩, ?_, (hy'_bd (Fin.last m)).2⟩
      dsimp only [lowerOf]
      split_ifs with hm0
      · exact (hy'_bd (Fin.last m)).1
      · refine max_le ?_ (hy'_bd (Fin.last m)).1
        exact hy'_mono (Fin.le_last _)
    · rintro ⟨y, z⟩ _
      simp [Fin.init_snoc, Fin.snoc_last]
    · intro y' _; exact Fin.snoc_init_self y'
    · rintro ⟨y, z⟩ _; rfl
  rw [← hsigma]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [mem_prefixFinset_iff] at hy
  exact sum_det_stepMatrix_snoc ha hb hab hm hy.2

/-- **Kreweras's Nonlinear-Boundary Determinant Theorem (Tuple Form)**: for weakly increasing
integer sequences `a, b : Fin n → ℤ` satisfying `b i ≤ a i` for all `i`, the number of bounded
monotone tuples `BoundedMonotoneTuple a b` equals `(krewerasMatrix a b).det`. -/
theorem card_boundedMonotoneTuple_eq_det_krewerasMatrix {n : ℕ} {a b : Fin n → ℤ}
    (ha : Monotone a) (hb : Monotone b) (hab : ∀ i, b i ≤ a i) :
    (Fintype.card (BoundedMonotoneTuple a b) : ℤ) = (krewerasMatrix a b).det := by
  have hind : ∀ (m : ℕ) (hm : m ≤ n),
      ∑ y ∈ prefixFinset a b m hm, (stepMatrix a b m y).det = (krewerasMatrix a b).det := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hfin0 : prefixFinset a b 0 hm = {Fin.elim0} := by
        ext y
        simp only [mem_prefixFinset_iff, Finset.mem_singleton]
        exact ⟨fun _ ↦ Subsingleton.elim y Fin.elim0,
          fun _ ↦ ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
      rw [hfin0, Finset.sum_singleton, stepMatrix_zero]
    | succ m ih =>
      intro hm
      have hlt : m < n := hm
      exact (prefixFinset_succ_sum ha hb hab hlt).trans (ih hlt.le)
  have hfull := hind n le_rfl
  have hones : ∑ y ∈ prefixFinset a b n le_rfl, (stepMatrix a b n y).det =
      ((prefixFinset a b n le_rfl).card : ℤ) := by
    have hcongr : ∑ y ∈ prefixFinset a b n le_rfl, (stepMatrix a b n y).det =
        ∑ _y ∈ prefixFinset a b n le_rfl, (1 : ℤ) := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [mem_prefixFinset_iff] at hy
      exact det_stepMatrix_full fun i ↦ (hy.2 i).1
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hones] at hfull
  have hcard : Fintype.card (BoundedMonotoneTuple a b) = (prefixFinset a b n le_rfl).card :=
    @Fintype.card_of_subtype (Fin n → ℤ) (fun y ↦ Monotone y ∧ ∀ i, b i ≤ y i ∧ y i ≤ a i)
      (prefixFinset a b n le_rfl)
      (fun y ↦ by simp only [mem_prefixFinset_iff, Fin.castLE_rfl, id_eq])
      (instFintypeBoundedMonotoneTuple a b)
  rw [hcard, hfull]

/-- Under the hypotheses of Kreweras's theorem, `(krewerasMatrix a b).det ≥ 1` because `b` itself
is a valid bounded monotone tuple. -/
theorem one_le_det_krewerasMatrix {n : ℕ} {a b : Fin n → ℤ}
    (ha : Monotone a) (hb : Monotone b) (hab : ∀ i, b i ≤ a i) :
    1 ≤ (krewerasMatrix a b).det := by
  rw [← card_boundedMonotoneTuple_eq_det_krewerasMatrix ha hb hab]
  have hne : Nonempty (BoundedMonotoneTuple a b) := ⟨⟨b, hb, fun i ↦ ⟨le_rfl, hab i⟩⟩⟩
  have hpos : 0 < Fintype.card (BoundedMonotoneTuple a b) := Fintype.card_pos
  omega

/-- **Kreweras's Nonlinear-Boundary Lattice-Path Determinant Theorem**: for `n > 0` and weakly
increasing integer sequences `a, b : Fin n → ℤ` satisfying `b i ≤ a i` for all `i`, the number of
height-bounded East--North lattice paths from `(0, b 0)` to `(n, a (n - 1))` equals
`(krewerasMatrix a b).det`. -/
theorem card_boundedLatticePath_eq_det_krewerasMatrix {n : ℕ} (hn : 0 < n) {a b : Fin n → ℤ}
    (ha : Monotone a) (hb : Monotone b) (hab : ∀ i, b i ≤ a i) :
    (Fintype.card (BoundedLatticePath hn a b) : ℤ) = (krewerasMatrix a b).det := by
  rw [Fintype.card_congr (boundedLatticePathEquivMonotone hn ha hb hab),
    card_boundedMonotoneTuple_eq_det_krewerasMatrix ha hb hab]

end KrewerasDeterminant

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Whenever `n > 0`, `b` is weakly increasing, and `b 0 > a 0`, row `0` of `krewerasMatrix a b`
is identically zero and hence `(krewerasMatrix a b).det = 0`. -/
theorem det_krewerasMatrix_eq_zero_of_lt {n : ℕ} (hn : 0 < n) {a b : Fin n → ℤ}
    (hb : Monotone b) (hba : a ⟨0, hn⟩ < b ⟨0, hn⟩) :
    (krewerasMatrix a b).det = 0 := by
  refine Matrix.det_eq_zero_of_row_eq_zero ⟨0, hn⟩ fun j ↦ ?_
  rw [krewerasMatrix_apply]
  have hbj : b ⟨0, hn⟩ ≤ b j := hb (Fin.le_def.mpr (Nat.zero_le _))
  have h0 : ((⟨0, hn⟩ : Fin n) : ℕ) = 0 := rfl
  exact Int.posChoose_of_lt (by rw [h0]; omega)

/-- Concrete `n = 2` non-vacuity witness `b = (0, 5)`, `a = (1, 6)` exercising a negative upper
binomial index `a 0 - b 1 + 1 = -3 < 0` where `(krewerasMatrix a b).det = 4` counts both bounded
monotone pairs and height-bounded East--North lattice paths. -/
example :
    ∃ a b : Fin 2 → ℤ,
      Monotone a ∧ Monotone b ∧ (∀ i, b i ≤ a i) ∧
      a 0 - b 1 + 1 < 0 ∧
      (krewerasMatrix a b).det = 4 ∧
      Fintype.card (BoundedMonotoneTuple a b) = 4 ∧
      Fintype.card (BoundedLatticePath Nat.zero_lt_two a b) = 4 := by
  let a : Fin 2 → ℤ := fun i ↦ if i.val = 0 then 1 else 6
  let b : Fin 2 → ℤ := fun i ↦ if i.val = 0 then 0 else 5
  have ha : Monotone a := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [a] at hij ⊢
  have hb : Monotone b := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [b] at hij ⊢
  have hab : ∀ i, b i ≤ a i := fun i ↦ by fin_cases i <;> simp [a, b]
  have hdet : (krewerasMatrix a b).det = 4 := by
    rw [Matrix.det_fin_two]
    simp [krewerasMatrix_apply, a, b, Int.posChoose_def]
  have htuple : Fintype.card (BoundedMonotoneTuple a b) = 4 := by
    have h := card_boundedMonotoneTuple_eq_det_krewerasMatrix ha hb hab
    omega
  have hpath : Fintype.card (BoundedLatticePath Nat.zero_lt_two a b) = 4 := by
    have h := card_boundedLatticePath_eq_det_krewerasMatrix Nat.zero_lt_two ha hb hab
    omega
  exact ⟨a, b, ha, hb, hab, by simp [a, b], hdet, htuple, hpath⟩

/-- Sharpness of `Monotone b` in Kreweras's theorem: for `b = (2, 0)` and `a = (2, 2)`, `a` is
monotone and `b i ≤ a i` for all `i`, yet `(krewerasMatrix a b).det = 0 ≠ 1 =
Fintype.card (BoundedMonotoneTuple a b)`. -/
theorem exists_not_monotone_lower_det_ne_card :
    ∃ a b : Fin 2 → ℤ,
      Monotone a ∧ ¬ Monotone b ∧ (∀ i, b i ≤ a i) ∧
      (krewerasMatrix a b).det = 0 ∧
      Fintype.card (BoundedMonotoneTuple a b) = 1 ∧
      (Fintype.card (BoundedMonotoneTuple a b) : ℤ) ≠ (krewerasMatrix a b).det := by
  let a : Fin 2 → ℤ := fun _ ↦ 2
  let b : Fin 2 → ℤ := fun i ↦ if i.val = 0 then 2 else 0
  have ha : Monotone a := monotone_const
  have hnb : ¬ Monotone b := fun h ↦ by
    have h01 := h (show (0 : Fin 2) ≤ 1 by decide)
    simp [b] at h01
  have hab : ∀ i, b i ≤ a i := fun i ↦ by fin_cases i <;> simp [a, b]
  have hdet : (krewerasMatrix a b).det = 0 := by
    rw [Matrix.det_fin_two]
    simp [krewerasMatrix_apply, a, b, Int.posChoose_def]
  have hcard : Fintype.card (BoundedMonotoneTuple a b) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨fun _ ↦ 2, monotone_const, fun i ↦ by fin_cases i <;> simp [a, b]⟩, ?_⟩
    rintro ⟨y, hy_mono, hy_bd⟩
    apply Subtype.ext; funext i
    have hy0_lo : 2 ≤ y ⟨0, by decide⟩ := (hy_bd ⟨0, by decide⟩).1
    have hy0_hi : y ⟨0, by decide⟩ ≤ 2 := (hy_bd ⟨0, by decide⟩).2
    have hy1_hi : y ⟨1, by decide⟩ ≤ 2 := (hy_bd ⟨1, by decide⟩).2
    have hy01 : y ⟨0, by decide⟩ ≤ y ⟨1, by decide⟩ := hy_mono (by decide)
    fin_cases i <;> dsimp only <;> omega
  exact ⟨a, b, ha, hnb, hab, hdet, hcard, by omega⟩

/-- Sharpness of `∀ i, b i ≤ a i`: for `b = (2, 2)` and `a = (1, 2)`, both `a` and `b` are
monotone, `b 0 > a 0`, and `(krewerasMatrix a b).det = 0`. -/
theorem exists_not_le_det_eq_zero :
    ∃ a b : Fin 2 → ℤ,
      Monotone a ∧ Monotone b ∧ ¬ (∀ i, b i ≤ a i) ∧ (krewerasMatrix a b).det = 0 := by
  let a : Fin 2 → ℤ := fun i ↦ if i.val = 0 then 1 else 2
  let b : Fin 2 → ℤ := fun _ ↦ 2
  have ha : Monotone a := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [a] at hij ⊢
  have hb : Monotone b := monotone_const
  have hnot : ¬ (∀ i, b i ≤ a i) := fun h ↦ by
    have h0 := h 0
    simp [a, b] at h0
  have hdet : (krewerasMatrix a b).det = 0 :=
    det_krewerasMatrix_eq_zero_of_lt (by decide) hb (by simp [a, b])
  exact ⟨a, b, ha, hb, hnot, hdet⟩

end Witnesses

end Combinatorics
