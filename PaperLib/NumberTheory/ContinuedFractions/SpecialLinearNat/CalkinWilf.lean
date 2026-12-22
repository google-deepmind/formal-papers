module

public import PaperLib.NumberTheory.ContinuedFractions.SpecialLinearNat.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The Calkin–Wilf Tree, Rational Enumeration, and Row Ratio Asymptotics

This module develops the Calkin–Wilf binary tree of positive coprime natural-number pairs, its
identifications with Dijkstra's `PaperLib.Nat.fusc` sequence and the breadth-first tree enumeration
`PaperLib.Matrix.SpecialLinearNat.treeEnum` of $SL_2(\mathbb{N}_0)$, Calkin and Wilf's explicit
bijection between positive integers and positive rational numbers $\mathbb{Q}_{>0}$, and the
Han–Masuda–Singh–Thiel closed-form formula $(3 \cdot 2^k - 1) / 2$ and limiting average $3 / 2$ for
the $k$-th row ratio sum of the Calkin–Wilf tree.

## Main declarations

* `PaperLib.Nat.cwLeft`, `PaperLib.Nat.cwRight`, `PaperLib.Nat.calkinWilfPair`,
  `PaperLib.Nat.calkinWilfPair_eq_fusc`: Calkin–Wilf left/right child maps, breadth-first pair
  enumeration indexed by `{k : ℕ // 1 ≤ k}`, and identification
  `calkinWilfPair k = (PaperLib.Nat.fusc k.1, PaperLib.Nat.fusc (k.1 + 1))`.
* `PaperLib.Matrix.SpecialLinearNat.mulVec_toNatMatrix_treeEnum_one_one`,
  `PaperLib.Matrix.SpecialLinearNat.mulVec_toNatMatrix_treeEnum_one_one_eq_fusc`,
  `PaperLib.Matrix.SpecialLinearNat.vecMul_one_one_transpose_toNatMatrix_treeEnum`,
  `PaperLib.Matrix.SpecialLinearNat.transpose_toNatMatrix_treeEnum_two_pow_add`: matrix-action
  bridges connecting `PaperLib.Matrix.SpecialLinearNat.treeEnum` to `PaperLib.Nat.calkinWilfPair`,
  `PaperLib.Nat.fusc`, and `PaperLib.sternBinaryMatrix`.
* `PaperLib.Nat.calkinWilfRow`, `PaperLib.Nat.length_calkinWilfRow`,
  `PaperLib.Nat.calkinWilfRow_eq_map_range`, `PaperLib.Nat.calkinWilfRow_reverse`: level-$k$ rows
  of the Calkin–Wilf tree, dyadic `PaperLib.Nat.fusc` indexing, and reversal-swap symmetry.
* `PaperLib.Nat.cwPairDecode`, `PaperLib.Nat.calkinWilfPairEquiv`, `PaperLib.Nat.calkinWilfRat`,
  `PaperLib.Nat.calkinWilfRat_bijective`, `PaperLib.Nat.calkinWilfRatEquiv`: Euclidean-descent
  decoder, bijection onto reduced positive natural pairs, and the Calkin–Wilf bijection
  `{k : ℕ // 1 ≤ k} ≃ {q : ℚ // 0 < q}`.
* `PaperLib.Nat.cwRowRatioSum`, `PaperLib.Nat.cwRowRatioSum_succ`,
  `PaperLib.Nat.cwRowRatioSum_eq`, `PaperLib.Nat.tendsto_cwRowRatioSum_div_two_pow`: exact $k$-th
  Calkin–Wilf row ratio sum $(3 \cdot 2^k - 1) / 2$ and asymptotic row average $3 / 2$.

## References

* N. Calkin and H. S. Wilf, *Recounting the rationals*, Amer. Math. Monthly 107 (2000), 360--363.
* M. B. Nathanson, *A forest of linear fractional transformations*, Int. J. Number Theory 11
  (2015), 1275--1299.
* S. Han, A. M. Masuda, S. Singh, and J. Thiel, *Mean row values in $(u, v)$-Calkin–Wilf trees*,
  in *Combinatorial and Additive Number Theory III*, Springer Proc. Math. Stat. 297 (2020),
  133--146.
* Anton Shakov, *Polynomials whose divisors are enumerated by $SL_2(N_0)$*, arXiv:2405.03552
  (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Nat

open _root_.Nat

section ChildMapsAndPairs

/-- Left child map $(a, b) \mapsto (a, a + b)$ of the Calkin–Wilf binary tree. -/
@[expose]
def cwLeft (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1, p.1 + p.2)

/-- Right child map $(a, b) \mapsto (a + b, b)$ of the Calkin–Wilf binary tree. -/
@[expose]
def cwRight (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1 + p.2, p.2)

/-- Definitional unfolding of `PaperLib.Nat.cwLeft`. -/
theorem cwLeft_def (p : ℕ × ℕ) : cwLeft p = (p.1, p.1 + p.2) := rfl

/-- Definitional unfolding of `PaperLib.Nat.cwRight`. -/
theorem cwRight_def (p : ℕ × ℕ) : cwRight p = (p.1 + p.2, p.2) := rfl

@[simp, grind =]
theorem cwLeft_mk (a b : ℕ) : cwLeft (a, b) = (a, a + b) := rfl

@[simp, grind =]
theorem cwRight_mk (a b : ℕ) : cwRight (a, b) = (a + b, b) := rfl

@[simp, grind =]
theorem cwLeft_fst (p : ℕ × ℕ) : (cwLeft p).1 = p.1 := rfl

@[simp, grind =]
theorem cwLeft_snd (p : ℕ × ℕ) : (cwLeft p).2 = p.1 + p.2 := rfl

@[simp, grind =]
theorem cwRight_fst (p : ℕ × ℕ) : (cwRight p).1 = p.1 + p.2 := rfl

@[simp, grind =]
theorem cwRight_snd (p : ℕ × ℕ) : (cwRight p).2 = p.2 := rfl

/-- Coordinate swap conjugates `cwLeft` into `cwRight`. -/
@[simp, grind =]
theorem swap_cwLeft (p : ℕ × ℕ) : (cwLeft p).swap = cwRight p.swap := by
  rcases p with ⟨a, b⟩
  simp [add_comm]

/-- Coordinate swap conjugates `cwRight` into `cwLeft`. -/
@[simp, grind =]
theorem swap_cwRight (p : ℕ × ℕ) : (cwRight p).swap = cwLeft p.swap := by
  rcases p with ⟨a, b⟩
  simp [add_comm]

/-- `cwLeft` preserves coprimality of components. -/
@[grind =]
theorem coprime_cwLeft_iff (p : ℕ × ℕ) :
    Nat.Coprime (cwLeft p).1 (cwLeft p).2 ↔ Nat.Coprime p.1 p.2 := by
  simp [Nat.coprime_self_add_right]

/-- `cwRight` preserves coprimality of components. -/
@[grind =]
theorem coprime_cwRight_iff (p : ℕ × ℕ) :
    Nat.Coprime (cwRight p).1 (cwRight p).2 ↔ Nat.Coprime p.1 p.2 := by
  simp [Nat.coprime_add_self_left]

/-- Breadth-first enumeration of the Calkin–Wilf tree indexed by `{k : ℕ // 1 ≤ k}`, defined by
`calkinWilfPair 1 = (1, 1)`, `calkinWilfPair (2 * k) = cwLeft (calkinWilfPair k)`, and
`calkinWilfPair (2 * k + 1) = cwRight (calkinWilfPair k)`. -/
def calkinWilfPair : {k : ℕ // 1 ≤ k} → ℕ × ℕ
  | ⟨k, _⟩ =>
    if hk1 : k = 1 then (1, 1)
    else if k % 2 = 0 then cwLeft (calkinWilfPair ⟨k / 2, by omega⟩)
    else cwRight (calkinWilfPair ⟨k / 2, by omega⟩)
termination_by k => k.val
decreasing_by all_goals omega

/-- Value of `calkinWilfPair` at `(1 : ℕ+)`. -/
@[simp, grind =]
theorem calkinWilfPair_one : calkinWilfPair (1 : ℕ+) = (1, 1) := by
  change calkinWilfPair ⟨1, le_rfl⟩ = (1, 1)
  rw [calkinWilfPair, dite_eq_left rfl]

/-- Value of `calkinWilfPair` at `⟨1, h⟩`. -/
theorem calkinWilfPair_mk_one (h : 1 ≤ 1 := le_rfl) : calkinWilfPair ⟨1, h⟩ = (1, 1) :=
  calkinWilfPair_one

/-- Left-child recursion of `calkinWilfPair`: `calkinWilfPair (2 * k) = cwLeft (calkinWilfPair k)`.
-/
@[simp, grind =]
theorem calkinWilfPair_two_mul {k : ℕ} (h : 1 ≤ 2 * k) :
    calkinWilfPair ⟨2 * k, h⟩ = cwLeft (calkinWilfPair ⟨k, by omega⟩) := by
  have hne : 2 * k ≠ 1 := by omega
  have hmod : (2 * k) % 2 = 0 := by omega
  rw [calkinWilfPair, dite_eq_right hne, ite_eq_left hmod]
  have hsub : (⟨(2 * k) / 2, by omega⟩ : {m : ℕ // 1 ≤ m}) = ⟨k, by omega⟩ :=
    Subtype.ext (by dsimp; omega)
  rw [hsub]

/-- Right-child recursion of `calkinWilfPair`:
`calkinWilfPair (2 * k + 1) = cwRight (calkinWilfPair k)` for `1 ≤ k`. -/
@[simp, grind =]
theorem calkinWilfPair_two_mul_add_one {k : ℕ} (hk : 1 ≤ k) (h : 1 ≤ 2 * k + 1 := by omega) :
    calkinWilfPair ⟨2 * k + 1, h⟩ = cwRight (calkinWilfPair ⟨k, hk⟩) := by
  have hne : 2 * k + 1 ≠ 1 := by omega
  have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
  rw [calkinWilfPair, dite_eq_right hne, ite_eq_right hmod]
  have hsub : (⟨(2 * k + 1) / 2, by omega⟩ : {m : ℕ // 1 ≤ m}) = ⟨k, hk⟩ :=
    Subtype.ext (by dsimp; omega)
  rw [hsub]

private lemma calkinWilfPair_eq_fusc_aux (n : ℕ) :
    ∀ k : {k : ℕ // 1 ≤ k}, k.val = n →
      calkinWilfPair k = (PaperLib.Nat.fusc k.val, PaperLib.Nat.fusc (k.val + 1)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro ⟨k, hk⟩ hk_eq
    dsimp at hk_eq
    subst hk_eq
    by_cases hk1 : k = 1
    · subst hk1
      simp
    · rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · have hm : 1 ≤ m := by omega
        rw [calkinWilfPair_two_mul hk, ih m (by omega) ⟨m, hm⟩ rfl]
        simp
      · have hm : 1 ≤ m := by omega
        have hsucc : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
        rw [calkinWilfPair_two_mul_add_one hm hk, ih m (by omega) ⟨m, hm⟩ rfl]
        simp only [cwRight_mk, PaperLib.Nat.fusc_two_mul_add_one, hsucc,
          PaperLib.Nat.fusc_two_mul]

/-- Calkin–Wilf–Stern bridge: the $k$-th breadth-first node of the Calkin–Wilf tree equals the
consecutive Stern diatomic pair `(PaperLib.Nat.fusc k, PaperLib.Nat.fusc (k + 1))`. -/
theorem calkinWilfPair_eq_fusc (k : {k : ℕ // 1 ≤ k}) :
    calkinWilfPair k = (PaperLib.Nat.fusc k.val, PaperLib.Nat.fusc (k.val + 1)) :=
  calkinWilfPair_eq_fusc_aux k.val k rfl

/-- First coordinate of `calkinWilfPair k` is `PaperLib.Nat.fusc k.1`. -/
@[simp, grind =]
theorem calkinWilfPair_fst (k : {k : ℕ // 1 ≤ k}) :
    (calkinWilfPair k).1 = PaperLib.Nat.fusc k.val := by
  rw [calkinWilfPair_eq_fusc]

/-- Second coordinate of `calkinWilfPair k` is `PaperLib.Nat.fusc (k.1 + 1)`. -/
@[simp, grind =]
theorem calkinWilfPair_snd (k : {k : ℕ // 1 ≤ k}) :
    (calkinWilfPair k).2 = PaperLib.Nat.fusc (k.val + 1) := by
  rw [calkinWilfPair_eq_fusc]

/-- First coordinate of `calkinWilfPair k` is strictly positive. -/
theorem calkinWilfPair_fst_pos (k : {k : ℕ // 1 ≤ k}) : 0 < (calkinWilfPair k).1 := by
  rw [calkinWilfPair_fst]
  exact PaperLib.Nat.fusc_pos (by have hk := k.property; omega)

/-- Second coordinate of `calkinWilfPair k` is strictly positive. -/
theorem calkinWilfPair_snd_pos (k : {k : ℕ // 1 ≤ k}) : 0 < (calkinWilfPair k).2 := by
  rw [calkinWilfPair_snd]
  exact PaperLib.Nat.fusc_pos (by omega)

/-- The two coordinates of every Calkin–Wilf pair `calkinWilfPair k` are coprime. -/
theorem calkinWilfPair_coprime (k : {k : ℕ // 1 ≤ k}) :
    Nat.Coprime (calkinWilfPair k).1 (calkinWilfPair k).2 := by
  rw [calkinWilfPair_fst, calkinWilfPair_snd]
  exact PaperLib.Nat.fusc_coprime_succ k.val

end ChildMapsAndPairs

end PaperLib.Nat

namespace PaperLib.Matrix.SpecialLinearNat

open _root_.Matrix

section MatrixActionBridge

/-- Column-vector action of `genS` implements `PaperLib.Nat.cwLeft`:
`(toNatMatrix genS) *ᵥ ![a, b] = ![a, a + b]`. -/
@[grind =]
theorem mulVec_toNatMatrix_genS (a b : ℕ) :
    Matrix.mulVec (toNatMatrix genS) ![a, b] = ![a, a + b] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Column-vector action of `genT` implements `PaperLib.Nat.cwRight`:
`(toNatMatrix genT) *ᵥ ![a, b] = ![a + b, b]`. -/
@[grind =]
theorem mulVec_toNatMatrix_genT (a b : ℕ) :
    Matrix.mulVec (toNatMatrix genT) ![a, b] = ![a + b, b] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma mulVec_toNatMatrix_treeEnum_aux (n : ℕ) :
    ∀ k : {k : ℕ // 1 ≤ k}, k.val = n →
      Matrix.mulVec (toNatMatrix (treeEnum k)) ![(1 : ℕ), 1] =
        ![(PaperLib.Nat.calkinWilfPair k).1, (PaperLib.Nat.calkinWilfPair k).2] := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro ⟨k, hk⟩ hk_eq
    dsimp at hk_eq
    subst hk_eq
    by_cases hk1 : k = 1
    · subst hk1
      rw [treeEnum_mk_one, PaperLib.Nat.calkinWilfPair_mk_one, toNatMatrix_one, Matrix.one_mulVec]
    · rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · have hm : 1 ≤ m := by omega
        rw [treeEnum_two_mul hk, PaperLib.Nat.calkinWilfPair_two_mul hk, toNatMatrix_mul,
          ← Matrix.mulVec_mulVec, ih m (by omega) ⟨m, hm⟩ rfl, mulVec_toNatMatrix_genS]
        rfl
      · have hm : 1 ≤ m := by omega
        rw [treeEnum_two_mul_add_one hm hk, PaperLib.Nat.calkinWilfPair_two_mul_add_one hm hk,
          toNatMatrix_mul, ← Matrix.mulVec_mulVec, ih m (by omega) ⟨m, hm⟩ rfl,
          mulVec_toNatMatrix_genT]
        rfl

/-- Acting on the column vector `![1, 1]` by the $k$-th matrix `treeEnum k` in
`PaperLib.Matrix.SpecialLinearNat` produces the $k$-th Calkin–Wilf pair. -/
theorem mulVec_toNatMatrix_treeEnum_one_one (k : {k : ℕ // 1 ≤ k}) :
    Matrix.mulVec (toNatMatrix (treeEnum k)) ![(1 : ℕ), 1] =
      ![(PaperLib.Nat.calkinWilfPair k).1, (PaperLib.Nat.calkinWilfPair k).2] :=
  mulVec_toNatMatrix_treeEnum_aux k.val k rfl

/-- Acting on the column vector `![1, 1]` by `toNatMatrix (treeEnum k)` yields the consecutive
Stern diatomic pair `![PaperLib.Nat.fusc k, PaperLib.Nat.fusc (k + 1)]`. -/
theorem mulVec_toNatMatrix_treeEnum_one_one_eq_fusc (k : {k : ℕ // 1 ≤ k}) :
    Matrix.mulVec (toNatMatrix (treeEnum k)) ![(1 : ℕ), 1] =
      ![PaperLib.Nat.fusc k.val, PaperLib.Nat.fusc (k.val + 1)] := by
  rw [mulVec_toNatMatrix_treeEnum_one_one, PaperLib.Nat.calkinWilfPair_fst,
    PaperLib.Nat.calkinWilfPair_snd]

/-- Transposed row-vector form of the `treeEnum`–`fusc` bridge:
`![1, 1] ᵥ* (toNatMatrix (treeEnum k))ᵀ = ![PaperLib.Nat.fusc k, PaperLib.Nat.fusc (k + 1)]`. -/
theorem vecMul_one_one_transpose_toNatMatrix_treeEnum (k : {k : ℕ // 1 ≤ k}) :
    Matrix.vecMul ![(1 : ℕ), 1] (toNatMatrix (treeEnum k))ᵀ =
      ![PaperLib.Nat.fusc k.val, PaperLib.Nat.fusc (k.val + 1)] := by
  rw [Matrix.vecMul_transpose, mulVec_toNatMatrix_treeEnum_one_one_eq_fusc]

/-- Exact transpose identification between the breadth-first $SL_2(\mathbb{N}_0)$ tree matrix
`treeEnum (2 ^ n + j)` ($j < 2^n$) and the $n$-bit Stern–Brocot binary matrix
`PaperLib.sternBinaryMatrix ℕ n j`. -/
theorem transpose_toNatMatrix_treeEnum_two_pow_add (n j : ℕ) (hj : j < 2 ^ n)
    (hpos : 1 ≤ 2 ^ n + j := by have hpow := @Nat.one_le_two_pow n; omega) :
    (toNatMatrix (treeEnum ⟨2 ^ n + j, hpos⟩))ᵀ = PaperLib.sternBinaryMatrix ℕ n j := by
  induction n generalizing j with
  | zero =>
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    have hsub : (⟨2 ^ 0 + 0, hpos⟩ : {k : ℕ // 1 ≤ k}) = ⟨1, le_rfl⟩ := Subtype.ext rfl
    rw [hsub, treeEnum_mk_one, toNatMatrix_one, Matrix.transpose_one,
      PaperLib.sternBinaryMatrix_zero]
  | succ n ih =>
    rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
    · have hm : m < 2 ^ n := by rw [pow_succ'] at hj; omega
      have hmpos : 1 ≤ 2 ^ n + m := by have hpow := @Nat.one_le_two_pow n; omega
      have hsub : (⟨2 ^ (n + 1) + 2 * m, hpos⟩ : {k : ℕ // 1 ≤ k}) =
          ⟨2 * (2 ^ n + m), by omega⟩ :=
        Subtype.ext (by dsimp; rw [pow_succ']; omega)
      have hS : (toNatMatrix genS)ᵀ = PaperLib.sternMatrixL ℕ := by
        ext r s; fin_cases r <;> fin_cases s <;> simp
      rw [hsub, treeEnum_two_mul, toNatMatrix_mul, Matrix.transpose_mul, ih m hm hmpos, hS,
        PaperLib.sternBinaryMatrix_succ_two_mul]
    · have hm : m < 2 ^ n := by rw [pow_succ'] at hj; omega
      have hmpos : 1 ≤ 2 ^ n + m := by have hpow := @Nat.one_le_two_pow n; omega
      have hsub : (⟨2 ^ (n + 1) + (2 * m + 1), hpos⟩ : {k : ℕ // 1 ≤ k}) =
          ⟨2 * (2 ^ n + m) + 1, by omega⟩ :=
        Subtype.ext (by dsimp; rw [pow_succ']; omega)
      have hT : (toNatMatrix genT)ᵀ = PaperLib.sternMatrixR ℕ := by
        ext r s; fin_cases r <;> fin_cases s <;> simp
      rw [hsub, treeEnum_two_mul_add_one hmpos, toNatMatrix_mul, Matrix.transpose_mul,
        ih m hm hmpos, hT, PaperLib.sternBinaryMatrix_succ_two_mul_add_one]

end MatrixActionBridge

end PaperLib.Matrix.SpecialLinearNat

namespace PaperLib.Nat

open _root_.Nat

section TreeRows

/-- The $k$-th row (level $k$) of the Calkin–Wilf tree, of length $2^k$, generated recursively
from `[(1, 1)]` by replacing each pair `p` with `[cwLeft p, cwRight p]`. -/
@[expose]
def calkinWilfRow : ℕ → List (ℕ × ℕ)
  | 0 => [(1, 1)]
  | k + 1 => (calkinWilfRow k).flatMap fun p ↦ [cwLeft p, cwRight p]

@[simp, grind =]
theorem calkinWilfRow_zero : calkinWilfRow 0 = [(1, 1)] := rfl

@[simp, grind =]
theorem calkinWilfRow_succ (k : ℕ) :
    calkinWilfRow (k + 1) = (calkinWilfRow k).flatMap fun p ↦ [cwLeft p, cwRight p] := rfl

private lemma map_range_two_mul {α : Type*} (m : ℕ) (f : ℕ → α) :
    (List.range (2 * m)).map f =
      (List.range m).flatMap fun j ↦ [f (2 * j), f (2 * j + 1)] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h2, List.range_succ, List.range_succ, List.map_append, List.map_append, ih,
      List.range_succ, List.flatMap_append]
    simp [List.append_assoc]

/-- Exact Stern diatomic formula for the $k$-th Calkin–Wilf row: `calkinWilfRow k` maps each
`j < 2 ^ k` to `(PaperLib.Nat.fusc (2 ^ k + j), PaperLib.Nat.fusc (2 ^ k + j + 1))`. -/
theorem calkinWilfRow_eq_map_range (k : ℕ) :
    calkinWilfRow k =
      (List.range (2 ^ k)).map fun j ↦
        (PaperLib.Nat.fusc (2 ^ k + j), PaperLib.Nat.fusc (2 ^ k + j + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [calkinWilfRow_succ, ih, List.flatMap_map]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ'
    conv_rhs => rw [hpow, map_range_two_mul]
    refine List.flatMap_congr fun j _ ↦ ?_
    have heven1 : 2 * 2 ^ k + 2 * j = 2 * (2 ^ k + j) := by omega
    have heven2 : 2 * 2 ^ k + 2 * j + 1 = 2 * (2 ^ k + j) + 1 := by omega
    have hodd1 : 2 * 2 ^ k + (2 * j + 1) = 2 * (2 ^ k + j) + 1 := by omega
    have hodd2 : 2 * 2 ^ k + (2 * j + 1) + 1 = 2 * (2 ^ k + j + 1) := by omega
    rw [cwLeft_mk, cwRight_mk, heven2, heven1, hodd2, hodd1, PaperLib.Nat.fusc_two_mul,
      PaperLib.Nat.fusc_two_mul_add_one, PaperLib.Nat.fusc_two_mul]

/-- Length of the $k$-th Calkin–Wilf row is $2^k$. -/
@[simp, grind =]
theorem length_calkinWilfRow (k : ℕ) : (calkinWilfRow k).length = 2 ^ k := by
  rw [calkinWilfRow_eq_map_range, List.length_map, List.length_range]

/-- Indexing formula for `calkinWilfRow k`: the $j$-th entry ($j < 2^k$) is
`(PaperLib.Nat.fusc (2 ^ k + j), PaperLib.Nat.fusc (2 ^ k + j + 1))`. -/
theorem calkinWilfRow_getElem (k j : ℕ) (hj : j < 2 ^ k)
    (hidx : j < (calkinWilfRow k).length := by rw [length_calkinWilfRow]; exact hj) :
    (calkinWilfRow k)[j]'hidx =
      (PaperLib.Nat.fusc (2 ^ k + j), PaperLib.Nat.fusc (2 ^ k + j + 1)) := by
  have h1 : (calkinWilfRow k)[j]'hidx =
      ((List.range (2 ^ k)).map fun i ↦
        (PaperLib.Nat.fusc (2 ^ k + i), PaperLib.Nat.fusc (2 ^ k + i + 1)))[j]'(by simp [hj]) := by
    congr 1
    exact calkinWilfRow_eq_map_range k
  rw [h1, List.getElem_map, List.getElem_range]

private lemma reverse_flatMap_cwChildren (l : List (ℕ × ℕ)) :
    (l.flatMap fun p ↦ [cwLeft p, cwRight p]).reverse =
      ((l.reverse.map Prod.swap).flatMap fun q ↦ [cwLeft q, cwRight q]).map Prod.swap := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.reverse_append, ih, List.reverse_cons, List.map_append,
      List.flatMap_append]
    rcases p with ⟨a, b⟩
    simp [add_comm]

/-- Swap-reversal symmetry of Calkin–Wilf rows: reversing `calkinWilfRow k` swaps the two
coordinates of every entry. -/
theorem calkinWilfRow_reverse (k : ℕ) :
    (calkinWilfRow k).reverse = (calkinWilfRow k).map Prod.swap := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [calkinWilfRow_succ, reverse_flatMap_cwChildren, ih, List.map_map, Prod.swap_swap_eq,
      List.map_id]

/-- Both coordinates of every pair in `calkinWilfRow k` are strictly positive. -/
theorem mem_calkinWilfRow_pos {k : ℕ} {p : ℕ × ℕ} (hp : p ∈ calkinWilfRow k) :
    0 < p.1 ∧ 0 < p.2 := by
  rw [calkinWilfRow_eq_map_range, List.mem_map] at hp
  rcases hp with ⟨j, _, rfl⟩
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  exact ⟨PaperLib.Nat.fusc_pos (by omega), PaperLib.Nat.fusc_pos (by omega)⟩

/-- Every pair in `calkinWilfRow k` consists of coprime natural numbers. -/
theorem mem_calkinWilfRow_coprime {k : ℕ} {p : ℕ × ℕ} (hp : p ∈ calkinWilfRow k) :
    Nat.Coprime p.1 p.2 := by
  rw [calkinWilfRow_eq_map_range, List.mem_map] at hp
  rcases hp with ⟨j, _, rfl⟩
  exact PaperLib.Nat.fusc_coprime_succ (2 ^ k + j)

end TreeRows

section RationalBijection

/-- Euclidean-descent decoder sending a positive coprime pair `(a, b)` to its unique positive
index in the Calkin–Wilf tree (defaulting to `1` on degenerate zero inputs). -/
def cwPairDecode (a b : ℕ) : {k : ℕ // 1 ≤ k} :=
  if ha : a = 0 then ⟨1, le_rfl⟩
  else if hb : b = 0 then ⟨1, le_rfl⟩
  else if hab : a = b then ⟨1, le_rfl⟩
  else if hlt : a < b then
    let m := cwPairDecode a (b - a)
    ⟨2 * m.val, by have hm := m.property; omega⟩
  else
    let m := cwPairDecode (a - b) b
    ⟨2 * m.val + 1, by have hm := m.property; omega⟩
termination_by a + b
decreasing_by all_goals omega

@[simp, grind =]
theorem cwPairDecode_self (a : ℕ) : cwPairDecode a a = ⟨1, le_rfl⟩ := by
  unfold cwPairDecode
  by_cases ha : a = 0
  · rw [dite_eq_left ha]
  · rw [dite_eq_right ha, dite_eq_right ha, dite_eq_left rfl]

/-- Left-branch reduction of `cwPairDecode`: for `0 < a` and `a < b`,
`cwPairDecode a b = 2 * cwPairDecode a (b - a)`. -/
theorem cwPairDecode_of_lt {a b : ℕ} (ha : 0 < a) (hlt : a < b) :
    cwPairDecode a b = ⟨2 * (cwPairDecode a (b - a)).val,
      by have hm := (cwPairDecode a (b - a)).property; omega⟩ := by
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hab : a ≠ b := by omega
  conv_lhs => unfold cwPairDecode
  simp [ha0, hb0, hab, hlt]

/-- Right-branch reduction of `cwPairDecode`: for `0 < b` and `b < a`,
`cwPairDecode a b = 2 * cwPairDecode (a - b) b + 1`. -/
theorem cwPairDecode_of_gt {a b : ℕ} (hb : 0 < b) (hgt : b < a) :
    cwPairDecode a b = ⟨2 * (cwPairDecode (a - b) b).val + 1,
      by have hm := (cwPairDecode (a - b) b).property; omega⟩ := by
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hab : a ≠ b := by omega
  have hnotlt : ¬ a < b := by omega
  conv_lhs => unfold cwPairDecode
  simp [ha0, hb0, hab, hnotlt]

@[simp, grind =]
theorem cwPairDecode_add_right {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    cwPairDecode a (a + b) = ⟨2 * (cwPairDecode a b).val,
      by have hm := (cwPairDecode a b).property; omega⟩ := by
  rw [cwPairDecode_of_lt ha (by omega)]
  simp

@[simp, grind =]
theorem cwPairDecode_add_left {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    cwPairDecode (a + b) b = ⟨2 * (cwPairDecode a b).val + 1,
      by have hm := (cwPairDecode a b).property; omega⟩ := by
  rw [cwPairDecode_of_gt hb (by omega)]
  simp

private lemma cwPairDecode_fusc_aux (n : ℕ) :
    ∀ k : {k : ℕ // 1 ≤ k}, k.val = n →
      cwPairDecode (PaperLib.Nat.fusc k.val) (PaperLib.Nat.fusc (k.val + 1)) = k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro ⟨k, hk⟩ hk_eq
    dsimp at hk_eq
    subst hk_eq
    by_cases hk1 : k = 1
    · subst hk1
      rw [PaperLib.Nat.fusc_one, PaperLib.Nat.fusc_two, cwPairDecode_self]
    · rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · have hm : 1 ≤ m := by omega
        have hpos1 : 0 < PaperLib.Nat.fusc m := PaperLib.Nat.fusc_pos (by omega)
        have hpos2 : 0 < PaperLib.Nat.fusc (m + 1) := PaperLib.Nat.fusc_pos (by omega)
        rw [PaperLib.Nat.fusc_two_mul, PaperLib.Nat.fusc_two_mul_add_one,
          cwPairDecode_add_right hpos1 hpos2]
        have hrec := ih m (by omega) ⟨m, hm⟩ rfl
        exact Subtype.ext (by dsimp; rw [hrec])
      · have hm : 1 ≤ m := by omega
        have hpos1 : 0 < PaperLib.Nat.fusc m := PaperLib.Nat.fusc_pos (by omega)
        have hpos2 : 0 < PaperLib.Nat.fusc (m + 1) := PaperLib.Nat.fusc_pos (by omega)
        have hsucc : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
        rw [PaperLib.Nat.fusc_two_mul_add_one, hsucc, PaperLib.Nat.fusc_two_mul,
          cwPairDecode_add_left hpos1 hpos2]
        have hrec := ih m (by omega) ⟨m, hm⟩ rfl
        exact Subtype.ext (by dsimp; rw [hrec])

/-- Left inverse property: `cwPairDecode` recovers `k` from
`(PaperLib.Nat.fusc k, PaperLib.Nat.fusc (k + 1))`. -/
theorem cwPairDecode_fusc (k : {k : ℕ // 1 ≤ k}) :
    cwPairDecode (PaperLib.Nat.fusc k.val) (PaperLib.Nat.fusc (k.val + 1)) = k :=
  cwPairDecode_fusc_aux k.val k rfl

private lemma calkinWilfPair_cwPairDecode_aux (s : ℕ) :
    ∀ a b : ℕ, a + b = s → 0 < a → 0 < b → Nat.Coprime a b →
      calkinWilfPair (cwPairDecode a b) = (a, b) := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b hs ha hb hcop
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hb' : 0 < b - a := by omega
      have hcop' : Nat.Coprime a (b - a) := by
        have hsum : a + (b - a) = b := by omega
        rwa [← hsum, Nat.coprime_self_add_right] at hcop
      rw [cwPairDecode_of_lt ha hlt, calkinWilfPair_two_mul]
      have hrec := ih (a + (b - a)) (by omega) a (b - a) rfl ha hb' hcop'
      rw [hrec, cwLeft_mk]
      exact Prod.ext rfl (by omega)
    · have ha1 : a = 1 := by simpa [Nat.Coprime] using hcop
      subst ha1
      rw [cwPairDecode_self, calkinWilfPair_mk_one]
    · have ha' : 0 < a - b := by omega
      have hcop' : Nat.Coprime (a - b) b := by
        have hsum : (a - b) + b = a := by omega
        rwa [← hsum, Nat.coprime_add_self_left] at hcop
      rw [cwPairDecode_of_gt hb hgt,
        calkinWilfPair_two_mul_add_one (cwPairDecode (a - b) b).property]
      have hrec := ih ((a - b) + b) (by omega) (a - b) b rfl ha' hb hcop'
      rw [hrec, cwRight_mk]
      exact Prod.ext (by omega) rfl

/-- Right inverse property: every positive coprime pair `(a, b)` appears in the Calkin–Wilf tree
at index `cwPairDecode a b`. -/
theorem calkinWilfPair_cwPairDecode {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    calkinWilfPair (cwPairDecode a b) = (a, b) :=
  calkinWilfPair_cwPairDecode_aux (a + b) a b rfl ha hb hcop

/-- Canonical equivalence between positive integers `{k : ℕ // 1 ≤ k}` and reduced pairs of
positive natural numbers `{p : ℕ × ℕ // 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2}` via the
Calkin–Wilf tree. -/
def calkinWilfPairEquiv :
    {k : ℕ // 1 ≤ k} ≃ {p : ℕ × ℕ // 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2} where
  toFun k := ⟨calkinWilfPair k, calkinWilfPair_fst_pos k, calkinWilfPair_snd_pos k,
    calkinWilfPair_coprime k⟩
  invFun p := cwPairDecode p.val.1 p.val.2
  left_inv k := by
    dsimp only
    rw [calkinWilfPair_fst, calkinWilfPair_snd]
    exact cwPairDecode_fusc k
  right_inv p := Subtype.ext
      (calkinWilfPair_cwPairDecode p.property.1 p.property.2.1 p.property.2.2)

@[simp]
theorem coe_calkinWilfPairEquiv (k : {k : ℕ // 1 ≤ k}) :
    (calkinWilfPairEquiv k : ℕ × ℕ) = calkinWilfPair k := by rfl

@[simp]
theorem calkinWilfPairEquiv_symm_apply
    (p : {p : ℕ × ℕ // 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2}) :
    calkinWilfPairEquiv.symm p = cwPairDecode p.val.1 p.val.2 := by rfl

/-- The Calkin–Wilf enumeration of positive rational numbers:
`calkinWilfRat k = PaperLib.Nat.fusc k / PaperLib.Nat.fusc (k + 1) ∈ {q : ℚ // 0 < q}`. -/
@[expose]
def calkinWilfRat (k : {k : ℕ // 1 ≤ k}) : {q : ℚ // 0 < q} :=
  ⟨(PaperLib.Nat.fusc k.val : ℚ) / (PaperLib.Nat.fusc (k.val + 1) : ℚ),
    _root_.div_pos (Nat.cast_pos.mpr (PaperLib.Nat.fusc_pos (by have hk := k.property; omega)))
      (Nat.cast_pos.mpr (PaperLib.Nat.fusc_pos (by omega)))⟩

/-- Underlying rational value of `calkinWilfRat k`. -/
@[simp, grind =]
theorem coe_calkinWilfRat (k : {k : ℕ // 1 ≤ k}) :
    (calkinWilfRat k : ℚ) =
        (PaperLib.Nat.fusc k.val : ℚ) / (PaperLib.Nat.fusc (k.val + 1) : ℚ) := rfl

/-- Value of `calkinWilfRat` at `(1 : ℕ+)`. -/
@[simp, grind =]
theorem calkinWilfRat_one : calkinWilfRat (1 : ℕ+) = ⟨1, one_pos⟩ := by
  apply Subtype.ext
  change (PaperLib.Nat.fusc 1 : ℚ) / (PaperLib.Nat.fusc 2 : ℚ) = 1
  simp

/-- Value of `calkinWilfRat` at `⟨1, h⟩`. -/
theorem calkinWilfRat_mk_one (h : 1 ≤ 1 := le_rfl) : calkinWilfRat ⟨1, h⟩ = ⟨1, one_pos⟩ :=
  calkinWilfRat_one

/-- Left-child rational recurrence:
`calkinWilfRat (2 * k) = calkinWilfRat k / (1 + calkinWilfRat k)`. -/
theorem calkinWilfRat_two_mul {k : ℕ} (hk : 1 ≤ k) (h : 1 ≤ 2 * k := by omega) :
    (calkinWilfRat ⟨2 * k, h⟩ : ℚ) =
      (calkinWilfRat ⟨k, hk⟩ : ℚ) / (1 + (calkinWilfRat ⟨k, hk⟩ : ℚ)) := by
  simp only [coe_calkinWilfRat, PaperLib.Nat.fusc_two_mul, PaperLib.Nat.fusc_two_mul_add_one,
    Nat.cast_add]
  have hb : (PaperLib.Nat.fusc (k + 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (PaperLib.Nat.fusc_pos (by omega)))
  have hab : (PaperLib.Nat.fusc k : ℚ) + (PaperLib.Nat.fusc (k + 1) : ℚ) ≠ 0 := by
    have h1 : (0 : ℚ) < PaperLib.Nat.fusc k := Nat.cast_pos.mpr (PaperLib.Nat.fusc_pos (by omega))
    have h2 : (0 : ℚ) < PaperLib.Nat.fusc (k + 1) :=
      Nat.cast_pos.mpr (PaperLib.Nat.fusc_pos (by omega))
    linarith
  field_simp
  ring

/-- Right-child rational recurrence: `calkinWilfRat (2 * k + 1) = 1 + calkinWilfRat k`. -/
theorem calkinWilfRat_two_mul_add_one {k : ℕ} (hk : 1 ≤ k) (h : 1 ≤ 2 * k + 1 := by omega) :
    (calkinWilfRat ⟨2 * k + 1, h⟩ : ℚ) = 1 + (calkinWilfRat ⟨k, hk⟩ : ℚ) := by
  have hsucc : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
  simp only [coe_calkinWilfRat, PaperLib.Nat.fusc_two_mul_add_one, hsucc, PaperLib.Nat.fusc_two_mul,
    Nat.cast_add]
  have hb : (PaperLib.Nat.fusc (k + 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (PaperLib.Nat.fusc_pos (by omega)))
  field_simp
  ring

private lemma eq_of_coprime_rat_div_eq {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (hab : Nat.Coprime a b) (hcd : Nat.Coprime c d)
    (heq : (a : ℚ) / (b : ℚ) = (c : ℚ) / (d : ℚ)) : a = c ∧ b = d := by
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  rw [div_eq_div_iff hb0 hd0] at heq
  have hmul : a * d = c * b := by exact_mod_cast heq
  have hac : a ∣ c := hab.dvd_of_dvd_mul_right ⟨d, hmul.symm⟩
  have hca : c ∣ a := hcd.dvd_of_dvd_mul_right ⟨b, hmul⟩
  have haeq : a = c := Nat.dvd_antisymm hac hca
  subst haeq
  by_cases ha0 : a = 0
  · subst ha0
    exact ⟨rfl, (Nat.coprime_zero_left b).mp hab ▸ ((Nat.coprime_zero_left d).mp hcd).symm⟩
  · exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha0) hmul.symm⟩

/-- Calkin and Wilf's explicit computable bijection `{k : ℕ // 1 ≤ k} ≃ {q : ℚ // 0 < q}` sending
`k` to `PaperLib.Nat.fusc k / PaperLib.Nat.fusc (k + 1)`. -/
def calkinWilfRatEquiv : {k : ℕ // 1 ≤ k} ≃ {q : ℚ // 0 < q} where
  toFun := calkinWilfRat
  invFun q := cwPairDecode q.val.num.natAbs q.val.den
  left_inv k := by
    dsimp only
    set q := (calkinWilfRat k).val
    have hqpos : 0 < q := (calkinWilfRat k).property
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hqpos
    have hnatAbs : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hnum_pos.le
    have hcast_num : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
      rw [← Int.cast_natCast, hnatAbs]
    have hdiv : (q.num.natAbs : ℚ) / (q.den : ℚ) =
        (PaperLib.Nat.fusc k.val : ℚ) / (PaperLib.Nat.fusc (k.val + 1) : ℚ) := by
      rw [hcast_num, Rat.num_div_den]
      exact coe_calkinWilfRat k
    obtain ⟨h1, h2⟩ := eq_of_coprime_rat_div_eq q.den_pos (PaperLib.Nat.fusc_pos (by omega))
      q.reduced (PaperLib.Nat.fusc_coprime_succ k.val) hdiv
    rw [h1, h2]
    exact cwPairDecode_fusc k
  right_inv q := by
    ext
    rw [coe_calkinWilfRat]
    have hnum_pos : 0 < q.val.num := Rat.num_pos.mpr q.property
    have ha : 0 < q.val.num.natAbs := Int.natAbs_pos.mpr (ne_of_gt hnum_pos)
    have hpair := calkinWilfPair_cwPairDecode ha q.val.den_pos q.val.reduced
    rw [calkinWilfPair_eq_fusc] at hpair
    have hfst : PaperLib.Nat.fusc (cwPairDecode q.val.num.natAbs q.val.den).val =
        q.val.num.natAbs :=
      congrArg Prod.fst hpair
    have hsnd : PaperLib.Nat.fusc ((cwPairDecode q.val.num.natAbs q.val.den).val + 1) = q.val.den :=
      congrArg Prod.snd hpair
    have hnatAbs : (q.val.num.natAbs : ℤ) = q.val.num := Int.natAbs_of_nonneg hnum_pos.le
    have hcast_num : (q.val.num.natAbs : ℚ) = (q.val.num : ℚ) := by
      rw [← Int.cast_natCast, hnatAbs]
    rw [hfst, hsnd, hcast_num, Rat.num_div_den]

@[simp]
theorem calkinWilfRatEquiv_apply (k : {k : ℕ // 1 ≤ k}) :
    calkinWilfRatEquiv k = calkinWilfRat k := by rfl

@[simp]
theorem calkinWilfRatEquiv_symm_apply (q : {q : ℚ // 0 < q}) :
    calkinWilfRatEquiv.symm q = cwPairDecode q.val.num.natAbs q.val.den := by rfl

theorem calkinWilfRatEquiv_symm_one :
    calkinWilfRatEquiv.symm ⟨1, one_pos⟩ = ⟨1, le_rfl⟩ := by
  rw [Equiv.symm_apply_eq, calkinWilfRatEquiv_apply, calkinWilfRat_mk_one]

/-- Calkin–Wilf theorem: `calkinWilfRat : {k : ℕ // 1 ≤ k} → {q : ℚ // 0 < q}` is bijective. -/
theorem calkinWilfRat_bijective : Function.Bijective calkinWilfRat :=
  calkinWilfRatEquiv.bijective

/-- `calkinWilfRat` is injective. -/
theorem calkinWilfRat_injective : Function.Injective calkinWilfRat :=
  calkinWilfRatEquiv.injective

/-- `calkinWilfRat` is surjective. -/
theorem calkinWilfRat_surjective : Function.Surjective calkinWilfRat :=
  calkinWilfRatEquiv.surjective

end RationalBijection

section RowRatioAsymptotics

/-- Sum of the rational values $a / b \in \mathbb{R}$ across the $k$-th row `calkinWilfRow k` of
the Calkin–Wilf tree. -/
@[expose]
noncomputable def cwRowRatioSum (k : ℕ) : ℝ :=
  ((calkinWilfRow k).map fun p ↦ (p.1 : ℝ) / p.2).sum

/-- Definitional unfolding of `cwRowRatioSum`. -/
theorem cwRowRatioSum_def (k : ℕ) :
    cwRowRatioSum k = ((calkinWilfRow k).map fun p ↦ (p.1 : ℝ) / p.2).sum := rfl

@[simp, grind =]
theorem cwRowRatioSum_zero : cwRowRatioSum 0 = 1 := by
  simp [cwRowRatioSum]

/-- Four-child reciprocal pairing identity on positive real numbers: the sum of the two child
ratios of `(a, b)` and the two child ratios of `(b, a)` equals `3 + a / b + b / a`. -/
theorem cw_four_child_ratio_sum {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a / (a + b) + (a + b) / b + (b / (b + a) + (b + a) / a) = 3 + a / b + b / a := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hab0 : a + b ≠ 0 := ne_of_gt (add_pos ha hb)
  have hba0 : b + a ≠ 0 := ne_of_gt (add_pos hb ha)
  field_simp
  ring

private lemma sum_map_flatMap_pair {α : Type*} (l : List α) (g₁ g₂ : α → ℝ) :
    (l.flatMap fun x ↦ [g₁ x, g₂ x]).sum = (l.map fun x ↦ g₁ x + g₂ x).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp [ih, add_assoc]

private lemma sum_map_add_real {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun x ↦ f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma sum_map_const_real {α : Type*} (l : List α) (c : ℝ) :
    (l.map fun _ ↦ c).sum = (l.length : ℝ) * c := by
  induction l with
  | nil => simp
  | cons _ xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
    ring

private lemma sum_map_swap_calkinWilfRow (k : ℕ) (h : ℕ × ℕ → ℝ) :
    ((calkinWilfRow k).map fun p ↦ h p.swap).sum = ((calkinWilfRow k).map h).sum := by
  have hmap : ((calkinWilfRow k).map fun p ↦ h p.swap) =
      ((calkinWilfRow k).map Prod.swap).map h := List.map_map.symm
  rw [hmap, ← calkinWilfRow_reverse, List.map_reverse, List.sum_reverse]

/-- Exact linear recurrence for Calkin–Wilf row ratio sums:
`cwRowRatioSum (k + 1) = cwRowRatioSum k + 3 * 2 ^ k / 2`. -/
theorem cwRowRatioSum_succ (k : ℕ) :
    cwRowRatioSum (k + 1) = cwRowRatioSum k + 3 * (2 : ℝ) ^ k / 2 := by
  let f : ℕ × ℕ → ℝ := fun p ↦ (p.1 : ℝ) / p.2
  let childSum : ℕ × ℕ → ℝ := fun p ↦ f (cwLeft p) + f (cwRight p)
  have hstep : cwRowRatioSum (k + 1) = ((calkinWilfRow k).map childSum).sum := by
    rw [cwRowRatioSum_def, calkinWilfRow_succ, List.map_flatMap]
    simpa [f, childSum] using
      sum_map_flatMap_pair (calkinWilfRow k) (fun p ↦ f (cwLeft p)) (fun p ↦ f (cwRight p))
  have hswap_child : ((calkinWilfRow k).map fun p ↦ childSum p.swap).sum =
      ((calkinWilfRow k).map childSum).sum :=
    sum_map_swap_calkinWilfRow k childSum
  have hswap_f : ((calkinWilfRow k).map fun p ↦ f p.swap).sum = cwRowRatioSum k :=
    sum_map_swap_calkinWilfRow k f
  have hpair : ((calkinWilfRow k).map fun p ↦ childSum p + childSum p.swap) =
      ((calkinWilfRow k).map fun p ↦ (3 : ℝ) + (f p + f p.swap)) := by
    refine List.map_congr_left fun p hp ↦ ?_
    obtain ⟨hp1, hp2⟩ := mem_calkinWilfRow_pos hp
    have ha : (0 : ℝ) < p.1 := Nat.cast_pos.mpr hp1
    have hb : (0 : ℝ) < p.2 := Nat.cast_pos.mpr hp2
    rcases p with ⟨a, b⟩
    dsimp [childSum, f, cwLeft, cwRight] at ha hb ⊢
    push_cast
    linarith [cw_four_child_ratio_sum ha hb]
  have hdouble : 2 * cwRowRatioSum (k + 1) = 3 * (2 : ℝ) ^ k + 2 * cwRowRatioSum k := by
    calc
      2 * cwRowRatioSum (k + 1)
          = ((calkinWilfRow k).map childSum).sum +
              ((calkinWilfRow k).map fun p ↦ childSum p.swap).sum := by
            rw [hswap_child, hstep]; ring
      _ = ((calkinWilfRow k).map fun p ↦ childSum p + childSum p.swap).sum :=
            (sum_map_add_real (calkinWilfRow k) childSum (fun p ↦ childSum p.swap)).symm
      _ = ((calkinWilfRow k).map fun p ↦ (3 : ℝ) + (f p + f p.swap)).sum := by
            rw [hpair]
      _ = ((calkinWilfRow k).map fun _ ↦ (3 : ℝ)).sum +
            (((calkinWilfRow k).map f).sum +
              ((calkinWilfRow k).map fun p ↦ f p.swap).sum) := by
            rw [sum_map_add_real, sum_map_add_real]
      _ = 3 * (2 : ℝ) ^ k + 2 * cwRowRatioSum k := by
            rw [sum_map_const_real, length_calkinWilfRow, Nat.cast_pow, Nat.cast_ofNat,
              ← cwRowRatioSum_def, hswap_f]
            ring
  linarith

/-- Closed-form Calkin–Wilf row ratio sum (Han–Masuda–Singh–Thiel 2019): the sum of the $2^k$
rational numbers in the $k$-th row of the Calkin–Wilf tree equals $(3 \cdot 2^k - 1) / 2$. -/
theorem cwRowRatioSum_eq (k : ℕ) :
    cwRowRatioSum k = (3 * (2 : ℝ) ^ k - 1) / 2 := by
  induction k with
  | zero =>
    rw [cwRowRatioSum_zero]
    norm_num
  | succ k ih =>
    rw [cwRowRatioSum_succ, ih, _root_.pow_succ']
    ring

/-- The average rational value across the $k$-th row of the Calkin–Wilf tree converges to $3 / 2$
as $k \to \infty$ (Han–Masuda–Singh–Thiel 2019). -/
theorem tendsto_cwRowRatioSum_div_two_pow :
    Filter.Tendsto (fun k ↦ cwRowRatioSum k / (2 : ℝ) ^ k) Filter.atTop (nhds (3 / 2 : ℝ)) := by
  have hfun : (fun k : ℕ ↦ cwRowRatioSum k / (2 : ℝ) ^ k) =
      fun k : ℕ ↦ (3 / 2 : ℝ) - (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
    ext k
    rw [cwRowRatioSum_eq, one_div, inv_pow]
    have hpow : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    field_simp
  rw [hfun]
  have hzero : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Filter.Tendsto (fun k : ℕ ↦ (3 / 2 : ℝ) - (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k)
      Filter.atTop (nhds ((3 / 2 : ℝ) - (1 / 2 : ℝ) * 0)) :=
    tendsto_const_nhds.sub (hzero.const_mul (1 / 2 : ℝ))
  simpa using hlim

end RowRatioAsymptotics

end PaperLib.Nat
