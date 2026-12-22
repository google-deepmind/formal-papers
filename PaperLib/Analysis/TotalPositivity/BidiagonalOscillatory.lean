module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.PluckerConvexHull
public import PaperLib.Analysis.TotalPositivity.Banded
public import PaperLib.Analysis.TotalPositivity.Basic
public import PaperLib.LinearAlgebra.Matrix.TotallyNonneg.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

import PaperLib.LinearAlgebra.Determinant.Condensation
import PaperLib.LinearAlgebra.Matrix.SymmetricMetzler
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Oscillatory Matrices, Positive Bidiagonal Factorizations, and Compound Primitivity

This module develops the theory of oscillatory matrices, unit positive bidiagonal matrices,
finite positive bidiagonal factorizations, compound-matrix irreducibility and primitivity,
cyclic list-product preservation, and leading-principal submatrix stability, entirely under
standard Lean axioms.

## Main declarations

* Oscillatory matrices: `Matrix.IsOscillatory` (re-exported from
  `PaperLib.Analysis.TotalPositivity.Banded`, with `isOscillatory_iff`, `.isTotallyNonneg`,
  `.det_pos`, `.transpose`, `isOscillatory_transpose_iff`, `IsTotallyPositive.isOscillatory`,
  `.pow`, `.compoundMatrix_isPrimitive`, `isOscillatory_iff_forall_compoundMatrix_isPrimitive`,
  `IsTotallyNonneg.principalMinor_pos_of_det_pos`, `.compoundMatrix_diag_pos`,
  `.mul_of_isTotallyNonneg`, `.of_isTotallyNonneg_mul`, `.mul`,
  `IsTotallyPositive.mul_of_isTotallyNonneg`, `IsTotallyPositive.of_isTotallyNonneg_mul`,
  `.of_mul_comm`).
* Unit bidiagonal matrices: `Matrix.finUnitLowerBidiagMat`, `Matrix.finUnitUpperBidiagMat`
  (evaluation, transpose, triangularity, determinant `= 1`,
  `submatrix_castSucc_finUnitLowerBidiagMat`, `submatrix_castSucc_finUnitUpperBidiagMat`, exact
  minor evaluation `det_submatrix_finUnitLowerBidiagMat` /
  `det_submatrix_finUnitUpperBidiagMat`, total nonnegativity, diagonal and adjacent-step
  compound-matrix evaluations).
* Finite positive bidiagonal products and arbitrary factor lists: `Matrix.finPosBidiagProd`
  (`det_finPosBidiagProd`, `isTotallyNonneg_finPosBidiagProd`, `det_finPosBidiagProd_pos`,
  `isTotallyNonneg_listProd_unitBidiag`, `det_listProd_unitBidiag_pos`,
  `isIrreducible_compoundMatrix_listProd_unitBidiag`,
  `isPrimitive_compoundMatrix_listProd_unitBidiag`, `isOscillatory_listProd_unitBidiag`,
  `compoundMatrix_finPosBidiagProd_diag_pos`, `isIrreducible_compoundMatrix_finPosBidiagProd`,
  `isPrimitive_compoundMatrix_finPosBidiagProd`, `isOscillatory_finPosBidiagProd`,
  `submatrix_castSucc_finPosBidiagProd`, `isOscillatory_submatrix_castSucc_finPosBidiagProd`).
* Intended-domain witness: `Matrix.exists_oscillatory_not_totallyPositive_bidiag_fin_three`.

## References

* F. R. Gantmacher and M. G. Krein, *Oscillation Matrices and Kernels and Small Vibrations
  of Mechanical Systems*, Revised ed., AMS Chelsea Publishing, 2002.
* S. M. Fallat and C. R. Johnson, *Totally Nonnegative Matrices*, Princeton University Press,
  2011.
* Amílcar Branquinho, Ana Foulquié-Moreno, Manuel Mañas, *Spectral theory for Markov chains with
  transition matrix admitting a stochastic bidiagonal factorization*, arXiv:2601.10890 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix BigOperators
open TauCeti.AlgebraicGeometry.KempfFlag

namespace Matrix

/-! ### 1. Oscillatory matrices and principal-minor positivity for nonsingular TN matrices -/

section OscillatoryDefs

variable {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]

theorem isOscillatory_iff {A : Matrix (Fin n) (Fin n) R} :
    A.IsOscillatory ↔ A.IsTotallyNonneg ∧ ∃ m : ℕ, 1 ≤ m ∧ (A ^ m).IsTotallyPositive :=
  isOscillatory_def A

theorem IsOscillatory.isTotallyNonneg {A : Matrix (Fin n) (Fin n) R} (hA : A.IsOscillatory) :
    A.IsTotallyNonneg :=
  ((isOscillatory_def A).mp hA).1

/-- Every square totally positive matrix is oscillatory (with exponent `m = 1`). -/
theorem IsTotallyPositive.isOscillatory {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsTotallyPositive) : A.IsOscillatory :=
  (isOscillatory_def A).mpr ⟨hA.isTotallyNonneg, 1, le_rfl, by simpa using hA⟩

/-- Every oscillatory matrix has strictly positive determinant. -/
theorem IsOscillatory.det_pos {A : Matrix (Fin n) (Fin n) R} (hA : A.IsOscillatory) :
    0 < A.det := by
  obtain ⟨hTN, m, hm, hTP⟩ := (isOscillatory_def A).mp hA
  have hdet_nn : 0 ≤ A.det := by
    simpa [submatrix_id_id] using hTN (rows := id) (cols := id) strictMono_id strictMono_id
  have hpow_pos : 0 < A.det ^ m := by
    rw [← det_pow]
    exact hTP.det_pos
  rcases hdet_nn.eq_or_lt with hzero | hpos
  · rw [← hzero, zero_pow (by omega : m ≠ 0)] at hpow_pos
    exact absurd hpow_pos (lt_irrefl 0)
  · exact hpos

/-- The transpose of an oscillatory matrix is oscillatory. -/
protected theorem IsOscillatory.transpose {A : Matrix (Fin n) (Fin n) R} (hA : A.IsOscillatory) :
    Aᵀ.IsOscillatory := by
  obtain ⟨hTN, m, hm, hTP⟩ := (isOscillatory_def A).mp hA
  refine (isOscillatory_def Aᵀ).mpr ⟨hTN.transpose, m, hm, ?_⟩
  rw [← transpose_pow]
  exact hTP.transpose

@[simp, grind =]
theorem isOscillatory_transpose_iff (A : Matrix (Fin n) (Fin n) R) :
    Aᵀ.IsOscillatory ↔ A.IsOscillatory :=
  ⟨fun h ↦ by simpa using h.transpose, IsOscillatory.transpose⟩

/-- Any positive power of a square totally positive matrix is totally positive. -/
theorem IsTotallyPositive.pow [IsStrictOrderedRing R] {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsTotallyPositive) {r : ℕ} (hr : 1 ≤ r) : (A ^ r).IsTotallyPositive := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  clear hr
  induction r with
  | zero => simpa using hA
  | succ r ih => rw [pow_succ]; exact ih.mul_square hA

/-- Every positive integer power of an oscillatory matrix is oscillatory. -/
theorem IsOscillatory.pow [IsStrictOrderedRing R] {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsOscillatory) {r : ℕ} (hr : 1 ≤ r) : (A ^ r).IsOscillatory := by
  obtain ⟨hTN, m, hm, hTP⟩ := (isOscillatory_def A).mp hA
  refine (isOscillatory_def (A ^ r)).mpr ⟨PaperLib.Matrix.IsTotallyNonneg.pow hTN r, m, hm, ?_⟩
  rw [← pow_mul, mul_comm, pow_mul]
  exact hTP.pow hr

end OscillatoryDefs

section CompoundBridge

variable {n : ℕ} {R : Type*} [CommRing R]

private lemma strictMono_eq_pluckerEmb {k : ℕ} (f : Fin k → Fin n) (hf : StrictMono f) :
    ∃ I : PluckerIdx n k, (I.emb : Fin k → Fin n) = f := by
  let S : Finset (Fin n) := Finset.univ.image f
  have hcard : S.card = k := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
  let I : PluckerIdx n k := ⟨S, hcard⟩
  refine ⟨I, ?_⟩
  have hrange : Set.range I.emb = Set.range f := by
    rw [PluckerIdx.range_emb]
    ext x
    simp [I, S]
  exact I.emb.strictMono.eq_of_range_eq hf hrange

/-- A square matrix on `Fin n` is totally nonnegative iff all of its compound matrices are
entrywise nonnegative. -/
theorem isTotallyNonneg_iff_forall_compoundMatrix_nonneg [LinearOrder R]
    (A : Matrix (Fin n) (Fin n) R) :
    A.IsTotallyNonneg ↔ ∀ k ≤ n, ∀ I J : PluckerIdx n k, 0 ≤ compoundMatrix k A I J := by
  constructor
  · intro hTN k _ I J
    exact hTN I.emb.strictMono J.emb.strictMono
  · intro h k rows cols hr hc
    have hkn : k ≤ n := by
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective rows hr.injective
    obtain ⟨I, hI⟩ := strictMono_eq_pluckerEmb rows hr
    obtain ⟨J, hJ⟩ := strictMono_eq_pluckerEmb cols hc
    rw [← hI, ← hJ]
    exact h k hkn I J

/-- A square matrix on `Fin n` is totally positive iff all of its compound matrices of order
`1 ≤ k ≤ n` are entrywise strictly positive. -/
theorem isTotallyPositive_iff_forall_compoundMatrix_pos [LinearOrder R] [IsStrictOrderedRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    A.IsTotallyPositive ↔
      ∀ k, 1 ≤ k → k ≤ n → ∀ I J : PluckerIdx n k, 0 < compoundMatrix k A I J := by
  constructor
  · intro hTP k _ _ I J
    exact hTP I.emb.strictMono J.emb.strictMono
  · intro h k rows cols hr hc
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hkn : k ≤ n := by
        simpa [Fintype.card_fin] using Fintype.card_le_of_injective rows hr.injective
      obtain ⟨I, hI⟩ := strictMono_eq_pluckerEmb rows hr
      obtain ⟨J, hJ⟩ := strictMono_eq_pluckerEmb cols hc
      rw [← hI, ← hJ]
      exact h k hk hkn I J

private lemma pow_apply_pos_of_le_of_nonneg [LinearOrder R] [IsStrictOrderedRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι R} (hM : ∀ i j, 0 ≤ M i j) {k : ℕ} (hk : 0 < k)
    (hpos : ∀ i j, 0 < (M ^ k) i j) :
    ∀ m, k ≤ m → ∀ i j, 0 < (M ^ m) i j := by
  have hrow : ∀ i : ι, ∃ l : ι, 0 < M i l := by
    intro i
    by_contra hno
    push Not at hno
    have hzero : ∀ l : ι, M i l = 0 := fun l ↦ le_antisymm (hno l) (hM i l)
    have hpow0 : ∀ r : ℕ, 1 ≤ r → ∀ j : ι, (M ^ r) i j = 0 := by
      intro r hr
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      intro j
      rw [pow_succ', Matrix.mul_apply]
      exact Finset.sum_eq_zero fun l _ ↦ by rw [hzero l, zero_mul]
    exact (hpos i i).ne' (hpow0 k hk i)
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact hpos
  | succ m _ ih =>
    intro i j
    obtain ⟨l, hl⟩ := hrow i
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_pos' (fun x _ ↦ mul_nonneg (hM i x) ?_)
      ⟨l, Finset.mem_univ l, mul_pos hl (ih l j)⟩
    exact pow_apply_nonneg hM m x j

private lemma compoundMatrix_pow_eq (k : ℕ) (A : Matrix (Fin n) (Fin n) R) (m : ℕ) :
    compoundMatrix k (A ^ m) = (compoundMatrix k A) ^ m := by
  induction m with
  | zero => simp [compoundMatrix_one]
  | succ m ih => rw [pow_succ, pow_succ, compoundMatrix_mul, ih]

/-- For any oscillatory matrix `A` and any `1 ≤ k ≤ n`, the `k`-th compound matrix
`compoundMatrix k A` is primitive. -/
theorem IsOscillatory.compoundMatrix_isPrimitive [LinearOrder R] [IsStrictOrderedRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsOscillatory) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (compoundMatrix k A).IsPrimitive := by
  obtain ⟨hTN, m, hm, hTP⟩ := (isOscillatory_def A).mp hA
  refine ⟨fun I J ↦ hTN I.emb.strictMono J.emb.strictMono, m, hm, fun I J ↦ ?_⟩
  rw [← compoundMatrix_pow_eq]
  exact (isTotallyPositive_iff_forall_compoundMatrix_pos (A ^ m)).mp hTP k hk1 hkn I J

/-- A totally nonnegative square matrix on `Fin n` is oscillatory if and only if its `k`-th
compound matrix is primitive for every `1 ≤ k ≤ n`. -/
theorem isOscillatory_iff_forall_compoundMatrix_isPrimitive [LinearOrder R] [IsStrictOrderedRing R]
    {A : Matrix (Fin n) (Fin n) R} (hTN : A.IsTotallyNonneg) :
    A.IsOscillatory ↔ ∀ k, 1 ≤ k → k ≤ n → (compoundMatrix k A).IsPrimitive := by
  constructor
  · intro hOsc k hk1 hkn
    exact hOsc.compoundMatrix_isPrimitive hk1 hkn
  · intro hprim
    classical
    choose m hm_pos hm_all using fun k : {k : ℕ // k ∈ Finset.Icc 1 n} ↦
      (hprim k.val (Finset.mem_Icc.mp k.property).1 (Finset.mem_Icc.mp k.property).2).exists_pos_pow
    let M : ℕ := max 1 ((Finset.Icc 1 n).attach.sup m)
    refine (isOscillatory_def A).mpr ⟨hTN, M, le_max_left _ _, ?_⟩
    rw [isTotallyPositive_iff_forall_compoundMatrix_pos]
    intro k hk1 hkn I J
    rw [compoundMatrix_pow_eq]
    let kk : {k : ℕ // k ∈ Finset.Icc 1 n} := ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkn⟩⟩
    have hle : m kk ≤ M :=
      le_trans (Finset.le_sup (Finset.mem_attach _ kk)) (le_max_right _ _)
    exact pow_apply_pos_of_le_of_nonneg (hprim k hk1 hkn).nonneg (hm_pos kk) (hm_all kk) M hle I J

end CompoundBridge

section PrincipalMinors

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma corner_entry_pos_of_isTotallyNonneg_det_pos {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) R} (hTN : A.IsTotallyNonneg) (hdet : 0 < A.det) :
    0 < A 0 0 := by
  have hnn : 0 ≤ A 0 0 := hTN.nonneg 0 0
  rcases hnn.eq_or_lt with h0 | hpos
  · exfalso
    have hprod : ∀ i j : Fin m, A 0 j.succ * A i.succ 0 = 0 := by
      intro i j
      have hmin := hTN (rows := ![0, i.succ]) (cols := ![0, j.succ])
        (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [Fin.succ_pos])
        (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [Fin.succ_pos])
      rw [det_fin_two] at hmin
      simp only [submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ← h0, zero_mul, zero_sub, neg_nonneg] at hmin
      exact le_antisymm hmin (mul_nonneg (hTN.nonneg 0 j.succ) (hTN.nonneg i.succ 0))
    by_cases hrow : ∀ j : Fin m, A 0 j.succ = 0
    · have hrow0 : ∀ j : Fin (m + 1), A 0 j = 0 := by
        intro j
        refine Fin.cases ?_ hrow j
        exact h0.symm
      exact hdet.ne' (det_eq_zero_of_row_eq_zero 0 hrow0)
    · push Not at hrow
      obtain ⟨j₀, hj₀⟩ := hrow
      have hcol0 : ∀ i : Fin (m + 1), A i 0 = 0 := by
        intro i
        refine Fin.cases h0.symm (fun i' ↦ ?_) i
        exact (mul_eq_zero.mp (hprod i' j₀)).resolve_left hj₀
      exact hdet.ne' (det_eq_zero_of_column_eq_zero 0 hcol0)
  · exact hpos

omit [LinearOrder R] [IsStrictOrderedRing R] in
private lemma det_fromBlocks_cons_eq {m r : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (rows cols : Fin r → Fin m) :
    (fromBlocks (of fun (_ _ : Fin 1) ↦ A 0 0) (of fun (_ : Fin 1) j ↦ A 0 (cols j).succ)
      (of fun i (_ : Fin 1) ↦ A (rows i).succ 0)
      (of fun i j ↦ A (rows i).succ (cols j).succ)).det =
      (A.submatrix (Fin.cons 0 (Fin.succ ∘ rows)) (Fin.cons 0 (Fin.succ ∘ cols))).det := by
  let e : Fin 1 ⊕ Fin r ≃ Fin (r + 1) :=
    (finSumFinEquiv (m := 1) (n := r)).trans (finCongr (Nat.add_comm 1 r))
  have he_inl : e (Sum.inl 0) = 0 := by
    ext; simp [e, finSumFinEquiv_apply_left]
  have he_inr : ∀ i : Fin r, e (Sum.inr i) = i.succ := by
    intro i; ext; simp [e, finSumFinEquiv_apply_right]
  have hsub : fromBlocks (of fun (_ _ : Fin 1) ↦ A 0 0)
      (of fun (_ : Fin 1) j ↦ A 0 (cols j).succ)
      (of fun i (_ : Fin 1) ↦ A (rows i).succ 0)
      (of fun i j ↦ A (rows i).succ (cols j).succ) =
      (A.submatrix (Fin.cons 0 (Fin.succ ∘ rows)) (Fin.cons 0 (Fin.succ ∘ cols))).submatrix
        e e := by
    ext a b
    cases a with
    | inl a =>
      fin_cases a
      cases b with
      | inl b => fin_cases b; simp [he_inl]
      | inr b => simp [he_inl, he_inr]
    | inr a =>
      cases b with
      | inl b => fin_cases b; simp [he_inl, he_inr]
      | inr b => simp [he_inr]
  rw [hsub]
  simpa using det_reindex_self e.symm
    (A.submatrix (Fin.cons 0 (Fin.succ ∘ rows)) (Fin.cons 0 (Fin.succ ∘ cols)))

private lemma strictMono_cons_zero_succ {m r : ℕ} {f : Fin r → Fin m} (hf : StrictMono f) :
    StrictMono (Fin.cons (0 : Fin (m + 1)) (Fin.succ ∘ f)) := by
  intro a b
  refine Fin.cases ?_ (fun a' ↦ ?_) a
  · refine Fin.cases (fun h ↦ absurd h (lt_irrefl 0)) (fun b' _ ↦ ?_) b
    simp [Fin.succ_pos]
  · refine Fin.cases (fun h ↦ absurd h (not_lt_of_ge (Fin.zero_le _))) (fun b' h ↦ ?_) b
    simp only [Fin.cons_succ, Function.comp_apply]
    exact Fin.succ_lt_succ_iff.mpr (hf (Fin.succ_lt_succ_iff.mp h))

private lemma borderedCorner_isTotallyNonneg {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) R} (hTN : A.IsTotallyNonneg) (h00 : 0 < A 0 0) :
    (borderedMinor (of fun (_ _ : Fin 1) ↦ A 0 0) (of fun (_ : Fin 1) j ↦ A 0 j.succ)
      (of fun i (_ : Fin 1) ↦ A i.succ 0) (of fun i j ↦ A i.succ j.succ)).IsTotallyNonneg := by
  intro r rows cols hr hc
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp
  · have hsub : (borderedMinor (of fun (_ _ : Fin 1) ↦ A 0 0)
        (of fun (_ : Fin 1) j ↦ A 0 j.succ) (of fun i (_ : Fin 1) ↦ A i.succ 0)
        (of fun i j ↦ A i.succ j.succ)).submatrix rows cols =
        borderedMinor (of fun (_ _ : Fin 1) ↦ A 0 0)
          (of fun (_ : Fin 1) j ↦ A 0 (cols j).succ)
          (of fun i (_ : Fin 1) ↦ A (rows i).succ 0)
          (of fun i j ↦ A (rows i).succ (cols j).succ) := by
      ext i j
      simp [borderedMinor_apply]
    rw [hsub, det_borderedMinor _ _ _ _ hrpos, det_fin_one, of_apply, det_fromBlocks_cons_eq]
    exact mul_nonneg (pow_nonneg h00.le _)
      (hTN (strictMono_cons_zero_succ hr) (strictMono_cons_zero_succ hc))

private lemma borderedCorner_det_pos {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) R} (h00 : 0 < A 0 0) (hdet : 0 < A.det) :
    0 < (borderedMinor (of fun (_ _ : Fin 1) ↦ A 0 0) (of fun (_ : Fin 1) j ↦ A 0 j.succ)
      (of fun i (_ : Fin 1) ↦ A i.succ 0) (of fun i j ↦ A i.succ j.succ)).det := by
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simp
  · rw [det_borderedMinor _ _ _ _ hmpos, det_fin_one, of_apply,
      det_fromBlocks_cons_eq A (fun i ↦ i) (fun j ↦ j)]
    have hcons_id : Fin.cons (0 : Fin (m + 1)) (Fin.succ ∘ fun i : Fin m ↦ i) = id := by
      funext x; refine Fin.cases rfl (fun _ ↦ rfl) x
    rw [hcons_id, submatrix_id_id]
    exact mul_pos (pow_pos h00 _) hdet

omit [LinearOrder R] [IsStrictOrderedRing R] in
private lemma det_submatrix_rev_self {m : ℕ} (A : Matrix (Fin m) (Fin m) R) :
    (A.submatrix Fin.rev Fin.rev).det = A.det := by
  have h := det_submatrix_rev A id id
  have hid : (Fin.rev : Fin m → Fin m) ∘ Fin.rev = id := funext Fin.rev_rev
  simpa [hid, submatrix_id_id] using h

/-- **Koteljanskii principal-minor positivity**: every principal minor of a nonsingular totally
nonnegative matrix is strictly positive. -/
theorem IsTotallyNonneg.principalMinor_pos_of_det_pos :
    ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) R}, A.IsTotallyNonneg → 0 < A.det →
      ∀ {k : ℕ} {f : Fin k → Fin n}, StrictMono f → 0 < (A.submatrix f f).det := by
  intro n
  induction n with
  | zero =>
    intro A _ _ k f hf
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · exact Fin.elim0 (f ⟨0, hk⟩)
  | succ m ih =>
    intro A hTN hdet k f hf
    have hcase0 : ∀ {B : Matrix (Fin (m + 1)) (Fin (m + 1)) R}, B.IsTotallyNonneg → 0 < B.det →
        ∀ {r : ℕ} {g : Fin (r + 1) → Fin (m + 1)}, StrictMono g → g 0 = 0 →
        0 < (B.submatrix g g).det := by
      intro B hBTN hBdet r g hg hg0
      have h00 : 0 < B 0 0 := corner_entry_pos_of_isTotallyNonneg_det_pos hBTN hBdet
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · simp [hg0, h00]
      · let S : Matrix (Fin m) (Fin m) R :=
          borderedMinor (of fun (_ _ : Fin 1) ↦ B 0 0) (of fun (_ : Fin 1) j ↦ B 0 j.succ)
            (of fun i (_ : Fin 1) ↦ B i.succ 0) (of fun i j ↦ B i.succ j.succ)
        have hgt : ∀ i : Fin r, 0 < g i.succ := fun i ↦ by rw [← hg0]; exact hg (Fin.succ_pos i)
        let g' : Fin r → Fin m := fun i ↦ (g i.succ).pred (hgt i).ne'
        have hg'_succ : ∀ i : Fin r, (g' i).succ = g i.succ := fun i ↦ Fin.succ_pred _ _
        have hg'_mono : StrictMono g' := fun a b hab ↦ by
          rw [← Fin.succ_lt_succ_iff, hg'_succ, hg'_succ]
          exact hg (Fin.succ_lt_succ_iff.mpr hab)
        have hcons_g : Fin.cons (0 : Fin (m + 1)) (Fin.succ ∘ g') = g := by
          funext x; refine Fin.cases hg0.symm (fun i ↦ hg'_succ i) x
        have hSsub : S.submatrix g' g' =
            borderedMinor (of fun (_ _ : Fin 1) ↦ B 0 0)
              (of fun (_ : Fin 1) j ↦ B 0 (g' j).succ)
              (of fun i (_ : Fin 1) ↦ B (g' i).succ 0)
              (of fun i j ↦ B (g' i).succ (g' j).succ) := by
          ext i j; simp [S, borderedMinor_apply]
        have hSpos : 0 < (S.submatrix g' g').det :=
          ih (borderedCorner_isTotallyNonneg hBTN h00) (borderedCorner_det_pos h00 hBdet) hg'_mono
        rw [hSsub, det_borderedMinor _ _ _ _ hrpos, det_fin_one, of_apply,
          det_fromBlocks_cons_eq, hcons_g] at hSpos
        exact pos_of_mul_pos_right hSpos (pow_nonneg h00.le _)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      by_cases hf0 : f 0 = 0
      · exact hcase0 hTN hdet hf hf0
      · have hmpos : 0 < m := by
          by_contra hm0
          have hm0' : m = 0 := by omega
          subst hm0'; exact hf0 (Fin.eq_zero (f 0))
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        let A' : Matrix (Fin (m' + 2)) (Fin (m' + 2)) R := A.submatrix Fin.rev Fin.rev
        have hA'TN : A'.IsTotallyNonneg := (isTotallyNonnegRect_rev_iff A).mpr hTN
        have hA'det : 0 < A'.det := by rw [det_submatrix_rev_self]; exact hdet
        have hcast_pos : 0 < (A'.submatrix Fin.castSucc Fin.castSucc).det :=
          hcase0 hA'TN hA'det (fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.mpr h) rfl
        have hrev_eq : A'.submatrix Fin.castSucc Fin.castSucc =
            (A.submatrix Fin.succ Fin.succ).submatrix Fin.rev Fin.rev := by
          ext i j; simp [A', Fin.rev_castSucc]
        have hBdet : 0 < (A.submatrix Fin.succ Fin.succ).det := by
          rw [hrev_eq, det_submatrix_rev_self] at hcast_pos; exact hcast_pos
        have hBTN : (A.submatrix Fin.succ Fin.succ).IsTotallyNonneg :=
          hTN.submatrix (fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr h)
            (fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr h)
        have hf_ne0 : ∀ i : Fin (r + 1), f i ≠ 0 := fun i ↦ by
          rcases eq_or_ne i 0 with rfl | hi
          · exact hf0
          · exact (lt_of_le_of_lt (Fin.zero_le (f 0)) (hf (Fin.pos_of_ne_zero hi))).ne'
        let g : Fin (r + 1) → Fin (m' + 1) := fun i ↦ (f i).pred (hf_ne0 i)
        have hg_mono : StrictMono g := fun a b hab ↦ by
          rw [← Fin.succ_lt_succ_iff, Fin.succ_pred, Fin.succ_pred]
          exact hf hab
        have hfg : (A.submatrix Fin.succ Fin.succ).submatrix g g = A.submatrix f f := by
          ext i j; simp [g]
        rw [← hfg]
        exact ih hBTN hBdet hg_mono

/-- Every principal minor of an oscillatory matrix is strictly positive. -/
theorem IsOscillatory.compoundMatrix_diag_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsOscillatory) (k : ℕ) (I : PluckerIdx n k) :
    0 < compoundMatrix k A I I :=
  hA.isTotallyNonneg.principalMinor_pos_of_det_pos hA.det_pos I.emb.strictMono

private lemma isIrreducible_mul_of_diag_pos_right {ι : Type*} [Fintype ι]
    {M N : Matrix ι ι R} (hM : M.IsIrreducible) (hN_nn : ∀ i j, 0 ≤ N i j)
    (hN_diag : ∀ i, 0 < N i i) : (M * N).IsIrreducible := by
  classical
  have hMN_nn : ∀ i j, 0 ≤ (M * N) i j := fun i j ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hM.nonneg i k) (hN_nn k j)
  have hdom : ∀ i j, 0 < M i j → 0 < (M * N) i j := fun i j hij ↦ by
    rw [Matrix.mul_apply]
    exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (hM.nonneg i k) (hN_nn k j))
      ⟨j, Finset.mem_univ j, mul_pos hij (hN_diag j)⟩
  rw [isIrreducible_iff_exists_pow_pos hMN_nn]
  have hM' := (isIrreducible_iff_exists_pow_pos hM.nonneg).mp hM
  have hpow_dom : ∀ r : ℕ, ∀ i j, 0 < (M ^ r) i j → 0 < ((M * N) ^ r) i j := by
    intro r
    induction r with
    | zero => intro i j hij; simpa using hij
    | succ r ih =>
      intro i j hij
      rw [pow_succ, Matrix.mul_apply] at hij ⊢
      obtain ⟨k, _, hk⟩ := (Finset.sum_pos_iff_of_nonneg fun x _ ↦
        mul_nonneg (pow_apply_nonneg hM.nonneg r i x) (hM.nonneg x j)).mp hij
      have hMr_pos : 0 < (M ^ r) i k := by
        by_contra hle; push Not at hle
        rw [le_antisymm hle (pow_apply_nonneg hM.nonneg r i k), zero_mul] at hk
        exact lt_irrefl 0 hk
      have hM_pos : 0 < M k j := by
        by_contra hle; push Not at hle
        rw [le_antisymm hle (hM.nonneg k j), mul_zero] at hk
        exact lt_irrefl 0 hk
      exact Finset.sum_pos'
        (fun x _ ↦ mul_nonneg (pow_apply_nonneg hMN_nn r i x) (hMN_nn x j))
        ⟨k, Finset.mem_univ k, mul_pos (ih i k hMr_pos) (hdom k j hM_pos)⟩
  intro i j
  obtain ⟨r, hr, hrpos⟩ := hM' i j
  exact ⟨r, hr, hpow_dom r i j hrpos⟩

/-- The product `A * B` of an oscillatory matrix `A` and a nonsingular totally nonnegative
matrix `B` is oscillatory. -/
theorem IsOscillatory.mul_of_isTotallyNonneg {n : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsOscillatory) (hB : B.IsTotallyNonneg) (hBdet : 0 < B.det) :
    (A * B).IsOscillatory := by
  rw [isOscillatory_iff_forall_compoundMatrix_isPrimitive (hA.isTotallyNonneg.mul hB)]
  intro k hk1 hkn
  rw [compoundMatrix_mul]
  have hA_irr : (compoundMatrix k A).IsIrreducible :=
    (hA.compoundMatrix_isPrimitive hk1 hkn).isIrreducible
  have hB_nn : ∀ I J : PluckerIdx n k, 0 ≤ compoundMatrix k B I J :=
    fun I J ↦ hB I.emb.strictMono J.emb.strictMono
  have hB_diag : ∀ I : PluckerIdx n k, 0 < compoundMatrix k B I I :=
    fun I ↦ hB.principalMinor_pos_of_det_pos hBdet I.emb.strictMono
  have hAB_irr : (compoundMatrix k A * compoundMatrix k B).IsIrreducible :=
    isIrreducible_mul_of_diag_pos_right hA_irr hB_nn hB_diag
  refine PaperLib.Matrix.IsIrreducible.isPrimitive_of_diag_pos hAB_irr fun I ↦ ?_
  rw [Matrix.mul_apply]
  exact Finset.sum_pos' (fun K _ ↦ mul_nonneg (hA_irr.nonneg I K) (hB_nn K I))
    ⟨I, Finset.mem_univ I, mul_pos (hA.compoundMatrix_diag_pos k I) (hB_diag I)⟩

/-- The product `B * A` of a nonsingular totally nonnegative matrix `B` and an oscillatory
matrix `A` is oscillatory. -/
theorem IsOscillatory.of_isTotallyNonneg_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hB : B.IsTotallyNonneg) (hBdet : 0 < B.det) (hA : A.IsOscillatory) :
    (B * A).IsOscillatory := by
  rw [← isOscillatory_transpose_iff, transpose_mul]
  exact hA.transpose.mul_of_isTotallyNonneg hB.transpose (by simpa using hBdet)

/-- The product of two oscillatory matrices is oscillatory. -/
theorem IsOscillatory.mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsOscillatory) (hB : B.IsOscillatory) : (A * B).IsOscillatory :=
  hA.mul_of_isTotallyNonneg hB.isTotallyNonneg hB.det_pos

/-- The product `A * B` of a totally positive matrix `A` and a nonsingular totally nonnegative
matrix `B` is totally positive. -/
theorem IsTotallyPositive.mul_of_isTotallyNonneg {n : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsTotallyPositive) (hB : B.IsTotallyNonneg) (hBdet : 0 < B.det) :
    (A * B).IsTotallyPositive := by
  rw [isTotallyPositive_iff_forall_compoundMatrix_pos]
  intro k hk1 hkn I J
  rw [compoundMatrix_mul, Matrix.mul_apply]
  refine Finset.sum_pos' (fun K _ ↦ mul_nonneg (hA.isTotallyNonneg I.emb.strictMono
      K.emb.strictMono) (hB K.emb.strictMono J.emb.strictMono))
    ⟨J, Finset.mem_univ J, mul_pos (hA I.emb.strictMono J.emb.strictMono)
      (hB.principalMinor_pos_of_det_pos hBdet J.emb.strictMono)⟩

/-- The product `B * A` of a nonsingular totally nonnegative matrix `B` and a totally positive
matrix `A` is totally positive. -/
theorem IsTotallyPositive.of_isTotallyNonneg_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hB : B.IsTotallyNonneg) (hBdet : 0 < B.det) (hA : A.IsTotallyPositive) :
    (B * A).IsTotallyPositive := by
  rw [← isTotallyPositive_transpose_iff, transpose_mul]
  exact hA.transpose.mul_of_isTotallyNonneg hB.transpose (by simpa using hBdet)

/-- **Cyclic Darboux preservation**: if `X` and `Y` are nonsingular totally nonnegative matrices
and `X * Y` is oscillatory, then `Y * X` is also oscillatory. -/
theorem IsOscillatory.of_mul_comm {n : ℕ} {X Y : Matrix (Fin n) (Fin n) R}
    (hX : X.IsTotallyNonneg) (hXdet : 0 < X.det) (hY : Y.IsTotallyNonneg) (hYdet : 0 < Y.det)
    (hXY : (X * Y).IsOscillatory) : (Y * X).IsOscillatory := by
  obtain ⟨_, m, hm, hTP⟩ := (isOscillatory_def (X * Y)).mp hXY
  have hpow : ∀ r : ℕ, (Y * X) ^ (r + 1) = Y * (X * Y) ^ r * X := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      calc (Y * X) ^ (r + 2)
          = (Y * X) ^ (r + 1) * (Y * X) := pow_succ _ _
        _ = Y * (X * Y) ^ r * X * (Y * X) := by rw [ih]
        _ = Y * ((X * Y) ^ r * (X * Y)) * X := by simp [mul_assoc]
        _ = Y * (X * Y) ^ (r + 1) * X := by rw [← pow_succ]
  refine (isOscillatory_def (Y * X)).mpr ⟨hY.mul hX, m + 1, by omega, ?_⟩
  rw [hpow m]
  exact (hTP.of_isTotallyNonneg_mul hY hYdet).mul_of_isTotallyNonneg hX hXdet

end PrincipalMinors

/-! ### 2. Unit bidiagonal matrices, exact minor formulas, and adjacent-minor positivity -/

section UnitBidiag

/-- The `n × n` unit lower bidiagonal matrix with diagonal entries `1` and subdiagonal entries
`a j` at `(j + 1, j)`. -/
def finUnitLowerBidiagMat {n : ℕ} {R : Type*} [Zero R] [One R] (a : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  of fun i j ↦ if i = j then 1 else if i.val = j.val + 1 then a j else 0

/-- The `n × n` unit upper bidiagonal matrix with diagonal entries `1` and superdiagonal entries
`b i` at `(i, i + 1)`. -/
def finUnitUpperBidiagMat {n : ℕ} {R : Type*} [Zero R] [One R] (b : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  of fun i j ↦ if i = j then 1 else if j.val = i.val + 1 then b i else 0

theorem finUnitLowerBidiagMat_def {n : ℕ} {R : Type*} [Zero R] [One R] (a : Fin n → R) :
    finUnitLowerBidiagMat a = of fun i j ↦ if i = j then 1 else if i.val =
      j.val + 1 then a j else 0 := by
  rfl

theorem finUnitUpperBidiagMat_def {n : ℕ} {R : Type*} [Zero R] [One R] (b : Fin n → R) :
    finUnitUpperBidiagMat b = of fun i j ↦ if i = j then 1 else if j.val =
      i.val + 1 then b i else 0 := by
  rfl

@[simp, grind =]
theorem finUnitLowerBidiagMat_apply {n : ℕ} {R : Type*} [Zero R] [One R] (a : Fin n →
    R) (i j : Fin n) :
    finUnitLowerBidiagMat a i j = if i = j then 1 else if i.val = j.val + 1 then a j else 0 := by
  rfl

@[simp, grind =]
theorem finUnitUpperBidiagMat_apply {n : ℕ} {R : Type*} [Zero R] [One R] (b : Fin n →
    R) (i j : Fin n) :
    finUnitUpperBidiagMat b i j = if i = j then 1 else if j.val = i.val + 1 then b i else 0 := by
  rfl

@[simp, grind =]
theorem transpose_finUnitLowerBidiagMat {n : ℕ} {R : Type*} [Zero R] [One R] (a : Fin n → R) :
    (finUnitLowerBidiagMat a)ᵀ = finUnitUpperBidiagMat a := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji]

@[simp, grind =]
theorem transpose_finUnitUpperBidiagMat {n : ℕ} {R : Type*} [Zero R] [One R] (b : Fin n → R) :
    (finUnitUpperBidiagMat b)ᵀ = finUnitLowerBidiagMat b := by
  rw [← transpose_finUnitLowerBidiagMat, transpose_transpose]

theorem isUpperTriangular_finUnitUpperBidiagMat {n : ℕ} {R : Type*} [Zero R] [One R] (b : Fin n →
    R) :
    (finUnitUpperBidiagMat b).IsUpperTriangular := by
  intro i j hij
  have hlt : j < i := hij
  have hne : i ≠ j := ne_of_gt hlt
  have hns : j.val ≠ i.val + 1 := by omega
  simp [hne, hns]

theorem isLowerTriangular_finUnitLowerBidiagMat {n : ℕ} {R : Type*} [Zero R] [One R] (a : Fin n →
    R) :
    (finUnitLowerBidiagMat a).BlockTriangular OrderDual.toDual := by
  intro i j hij
  have hlt : i < j := hij
  have hne : i ≠ j := ne_of_lt hlt
  have hns : i.val ≠ j.val + 1 := by omega
  simp [hne, hns]

@[simp]
theorem det_finUnitUpperBidiagMat {n : ℕ} {R : Type*} [CommRing R] (b : Fin n → R) :
    (finUnitUpperBidiagMat b).det = 1 := by
  rw [det_of_isUpperTriangular (isUpperTriangular_finUnitUpperBidiagMat b)]
  simp

@[simp]
theorem det_finUnitLowerBidiagMat {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R) :
    (finUnitLowerBidiagMat a).det = 1 := by
  rw [← det_transpose, transpose_finUnitLowerBidiagMat, det_finUnitUpperBidiagMat]

@[simp]
theorem submatrix_castSucc_finUnitLowerBidiagMat {n : ℕ} {R : Type*} [Zero R] [One R]
    (a : Fin (n + 1) → R) :
    (finUnitLowerBidiagMat a).submatrix Fin.castSucc Fin.castSucc =
      finUnitLowerBidiagMat (fun j ↦ a j.castSucc) := by
  ext i j
  simp [finUnitLowerBidiagMat_apply]

@[simp]
theorem submatrix_castSucc_finUnitUpperBidiagMat {n : ℕ} {R : Type*} [Zero R] [One R]
    (b : Fin (n + 1) → R) :
    (finUnitUpperBidiagMat b).submatrix Fin.castSucc Fin.castSucc =
      finUnitUpperBidiagMat (fun i ↦ b i.castSucc) := by
  ext i j
  simp [finUnitUpperBidiagMat_apply]

/-- Every finite minor of a unit lower bidiagonal matrix with strictly increasing row and column
indices equals the product of its diagonal entries. -/
theorem det_submatrix_finUnitLowerBidiagMat {n k : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) {rows cols : Fin k → Fin n} (hr : StrictMono rows) (hc : StrictMono cols) :
    ((finUnitLowerBidiagMat a).submatrix rows cols).det =
      ∏ r : Fin k, finUnitLowerBidiagMat a (rows r) (cols r) := by
  classical
  rw [det_apply', Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
  · simp
  · intro σ _ hσ
    suffices ∃ r : Fin k, finUnitLowerBidiagMat a (rows (σ r)) (cols r) = 0 by
      obtain ⟨r, hr0⟩ := this
      simp only [submatrix_apply]
      rw [Finset.prod_eq_zero (Finset.mem_univ r) hr0, mul_zero]
    by_contra hall; push Not at hall
    let S := Finset.univ.filter fun x : Fin k ↦ σ x ≠ x
    have hne_set : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hσ; refine Equiv.ext fun x ↦ ?_
      have hx : x ∉ S := by simp [hempty]
      simpa [S] using hx
    let r : Fin k := S.min' hne_set
    have hσr_ne : σ r ≠ r := (Finset.mem_filter.mp (Finset.min'_mem S hne_set)).2
    have hmin : ∀ x : Fin k, x < r → σ x = x := fun x hx ↦ by
      by_contra hne
      exact not_lt_of_ge (Finset.min'_le S x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩)) hx
    have hr_lt_σr : r < σ r := by
      rcases lt_trichotomy r (σ r) with hlt | heq | hgt
      · exact hlt
      · exact absurd heq.symm hσr_ne
      · exact absurd (σ.injective (hmin (σ r) hgt)) hσr_ne
    let s : Fin k := σ.symm r
    have hσs : σ s = r := σ.apply_symm_apply r
    have hs_ne : s ≠ r := fun h ↦ hσr_ne (by simpa [h] using hσs)
    have hr_lt_s : r < s := by
      rcases lt_trichotomy r s with hlt | heq | hgt
      · exact hlt
      · exact absurd heq.symm hs_ne
      · exact absurd (hmin s hgt ▸ hσs) hs_ne
    have h1 := hall r; have h2 := hall s; rw [hσs] at h2
    have hb1 : (rows (σ r)).val ≤ (cols r).val + 1 := by
      simp only [finUnitLowerBidiagMat_apply] at h1
      split_ifs at h1 <;> first | omega | exact absurd rfl h1
    have hb2 : (cols s).val ≤ (rows r).val := by
      simp only [finUnitLowerBidiagMat_apply] at h2
      split_ifs at h2 <;> first | omega | exact absurd rfl h2
    have hrows_lt : (rows r).val < (rows (σ r)).val := hr hr_lt_σr
    have hcols_lt : (cols r).val < (cols s).val := hc hr_lt_s
    omega
  · intro h1; exact absurd (Finset.mem_univ 1) h1

/-- Every finite minor of a unit upper bidiagonal matrix with strictly increasing row and column
indices equals the product of its diagonal entries. -/
theorem det_submatrix_finUnitUpperBidiagMat {n k : ℕ} {R : Type*} [CommRing R]
    (b : Fin n → R) {rows cols : Fin k → Fin n} (hr : StrictMono rows) (hc : StrictMono cols) :
    ((finUnitUpperBidiagMat b).submatrix rows cols).det =
      ∏ r : Fin k, finUnitUpperBidiagMat b (rows r) (cols r) := by
  have h := det_submatrix_finUnitLowerBidiagMat b hc hr
  rw [← det_transpose, transpose_submatrix, transpose_finUnitLowerBidiagMat] at h
  rw [h]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  simp [finUnitLowerBidiagMat_apply, finUnitUpperBidiagMat_apply, eq_comm]

/-- A unit lower bidiagonal matrix with nonnegative subdiagonal entries is totally nonnegative. -/
theorem isTotallyNonneg_finUnitLowerBidiagMat {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {a : Fin n → R} (ha : ∀ j : Fin n, j.val + 1 < n → 0 ≤ a j) :
    (finUnitLowerBidiagMat a).IsTotallyNonneg := by
  intro k rows cols hr hc
  rw [det_submatrix_finUnitLowerBidiagMat a hr hc]
  refine Finset.prod_nonneg fun r _ ↦ ?_
  simp only [finUnitLowerBidiagMat_apply]
  split_ifs with h1 h2
  · exact zero_le_one
  · exact ha (cols r) (by omega)
  · exact le_rfl

/-- A unit upper bidiagonal matrix with nonnegative superdiagonal entries is totally nonnegative. -/
theorem isTotallyNonneg_finUnitUpperBidiagMat {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {b : Fin n → R} (hb : ∀ i : Fin n, i.val + 1 < n → 0 ≤ b i) :
    (finUnitUpperBidiagMat b).IsTotallyNonneg := by
  rw [← transpose_finUnitLowerBidiagMat]
  exact (isTotallyNonneg_finUnitLowerBidiagMat hb).transpose

theorem compoundMatrix_finUnitLowerBidiagMat_apply {n k : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (I J : PluckerIdx n k) :
    compoundMatrix k (finUnitLowerBidiagMat a) I J =
      ∏ r : Fin k, finUnitLowerBidiagMat a (I.emb r) (J.emb r) :=
  det_submatrix_finUnitLowerBidiagMat a I.emb.strictMono J.emb.strictMono

theorem compoundMatrix_finUnitUpperBidiagMat_apply {n k : ℕ} {R : Type*} [CommRing R]
    (b : Fin n → R) (I J : PluckerIdx n k) :
    compoundMatrix k (finUnitUpperBidiagMat b) I J =
      ∏ r : Fin k, finUnitUpperBidiagMat b (I.emb r) (J.emb r) :=
  det_submatrix_finUnitUpperBidiagMat b I.emb.strictMono J.emb.strictMono

@[simp]
theorem compoundMatrix_finUnitLowerBidiagMat_diag {n k : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (I : PluckerIdx n k) :
    compoundMatrix k (finUnitLowerBidiagMat a) I I = 1 := by
  rw [compoundMatrix_finUnitLowerBidiagMat_apply]
  simp

@[simp]
theorem compoundMatrix_finUnitUpperBidiagMat_diag {n k : ℕ} {R : Type*} [CommRing R]
    (b : Fin n → R) (I : PluckerIdx n k) :
    compoundMatrix k (finUnitUpperBidiagMat b) I I = 1 := by
  rw [compoundMatrix_finUnitUpperBidiagMat_apply]
  simp

/-- Exact evaluation of `compoundMatrix k (finUnitLowerBidiagMat a) I J` on an elementary downward
step (decreasing a single element `I.emb r₀` by `1`). -/
theorem compoundMatrix_finUnitLowerBidiagMat_downStep {n k : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) {I J : PluckerIdx n k} {r₀ : Fin k}
    (hagree : ∀ r : Fin k, r ≠ r₀ → I.emb r = J.emb r)
    (hstep : (I.emb r₀).val = (J.emb r₀).val + 1) :
    compoundMatrix k (finUnitLowerBidiagMat a) I J = a (J.emb r₀) := by
  rw [compoundMatrix_finUnitLowerBidiagMat_apply, Finset.prod_eq_single r₀]
  · have hne : I.emb r₀ ≠ J.emb r₀ := fun h ↦ by omega
    simp [hne, hstep]
  · intro r _ hr
    simp [hagree r hr]
  · intro h; exact absurd (Finset.mem_univ r₀) h

/-- Exact evaluation of `compoundMatrix k (finUnitUpperBidiagMat b) I J` on an elementary upward
step (increasing a single element `I.emb r₀` by `1`). -/
theorem compoundMatrix_finUnitUpperBidiagMat_upStep {n k : ℕ} {R : Type*} [CommRing R]
    (b : Fin n → R) {I J : PluckerIdx n k} {r₀ : Fin k}
    (hagree : ∀ r : Fin k, r ≠ r₀ → I.emb r = J.emb r)
    (hstep : (J.emb r₀).val = (I.emb r₀).val + 1) :
    compoundMatrix k (finUnitUpperBidiagMat b) I J = b (I.emb r₀) := by
  rw [compoundMatrix_finUnitUpperBidiagMat_apply, Finset.prod_eq_single r₀]
  · have hne : I.emb r₀ ≠ J.emb r₀ := fun h ↦ by omega
    simp [hne, hstep]
  · intro r _ hr
    simp [hagree r hr]
  · intro h; exact absurd (Finset.mem_univ r₀) h

end UnitBidiag

/-! ### 3. Finite positive bidiagonal factorizations and compound-matrix irreducibility -/

section PosBidiagProd

/-- Finite bidiagonal factorization product `L_1 ⋯ L_p · diag(d) · U_q ⋯ U_1`, where each `L_r`
is `finUnitLowerBidiagMat (a r)` and each `U_s` is `finUnitUpperBidiagMat (b s)`. -/
def finPosBidiagProd {n p q : ℕ} {R : Type*} [CommRing R]
    (a : Fin p → Fin n → R) (d : Fin n → R) (b : Fin q → Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  ((List.ofFn fun r : Fin p ↦ finUnitLowerBidiagMat (a r)).prod) * diagonal d *
    ((List.ofFn fun s : Fin q ↦ finUnitUpperBidiagMat (b s)).reverse.prod)

theorem finPosBidiagProd_def {n p q : ℕ} {R : Type*} [CommRing R]
    (a : Fin p → Fin n → R) (d : Fin n → R) (b : Fin q → Fin n → R) :
    finPosBidiagProd a d b =
      ((List.ofFn fun r : Fin p ↦ finUnitLowerBidiagMat (a r)).prod) * diagonal d *
        ((List.ofFn fun s : Fin q ↦ finUnitUpperBidiagMat (b s)).reverse.prod) := by
  rfl

private lemma det_list_prod_eq_one {n : ℕ} {R : Type*} [CommRing R]
    (L : List (Matrix (Fin n) (Fin n) R)) (hL : ∀ M ∈ L, M.det = 1) : L.prod.det = 1 := by
  induction L with
  | nil => simp
  | cons M Ms ih =>
    rw [List.prod_cons, det_mul, hL M List.mem_cons_self, one_mul]
    exact ih fun N hN ↦ hL N (List.mem_cons_of_mem M hN)

/-- The determinant of `finPosBidiagProd a d b` is `∏ i, d i`. -/
@[simp]
theorem det_finPosBidiagProd {n p q : ℕ} {R : Type*} [CommRing R]
    (a : Fin p → Fin n → R) (d : Fin n → R) (b : Fin q → Fin n → R) :
    (finPosBidiagProd a d b).det = ∏ i : Fin n, d i := by
  rw [finPosBidiagProd_def, det_mul, det_mul, det_diagonal]
  have hL : ((List.ofFn fun r : Fin p ↦ finUnitLowerBidiagMat (a r)).prod).det = 1 := by
    refine det_list_prod_eq_one _ fun M hM ↦ ?_
    rw [List.mem_ofFn] at hM
    obtain ⟨r, rfl⟩ := hM
    exact det_finUnitLowerBidiagMat (a r)
  have hU : ((List.ofFn fun s : Fin q ↦ finUnitUpperBidiagMat (b s)).reverse.prod).det = 1 := by
    refine det_list_prod_eq_one _ fun M hM ↦ ?_
    rw [List.mem_reverse, List.mem_ofFn] at hM
    obtain ⟨s, rfl⟩ := hM
    exact det_finUnitUpperBidiagMat (b s)
  rw [hL, hU, one_mul, mul_one]

private lemma isTotallyNonneg_list_prod {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (L : List (Matrix (Fin n) (Fin n) R))
    (hL : ∀ M ∈ L, M.IsTotallyNonneg) : L.prod.IsTotallyNonneg := by
  induction L with
  | nil => exact (IsTotallyNonneg.one : (1 : Matrix (Fin n) (Fin n) R).IsTotallyNonneg)
  | cons M Ms ih =>
    rw [List.prod_cons]
    exact (hL M List.mem_cons_self).mul (ih fun N hN ↦ hL N (List.mem_cons_of_mem M hN))

/-- A finite bidiagonal product with nonnegative factors is totally nonnegative. -/
theorem isTotallyNonneg_finPosBidiagProd {n p q : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {a : Fin p → Fin n → R} {d : Fin n → R} {b : Fin q → Fin n → R}
    (ha : ∀ r j, j.val + 1 < n → 0 ≤ a r j) (hd : ∀ i, 0 ≤ d i)
    (hb : ∀ s i, i.val + 1 < n → 0 ≤ b s i) :
    (finPosBidiagProd a d b).IsTotallyNonneg := by
  rw [finPosBidiagProd_def]
  have hL : ((List.ofFn fun r : Fin p ↦ finUnitLowerBidiagMat (a r)).prod).IsTotallyNonneg := by
    refine isTotallyNonneg_list_prod _ fun M hM ↦ ?_
    rw [List.mem_ofFn] at hM
    obtain ⟨r, rfl⟩ := hM
    exact isTotallyNonneg_finUnitLowerBidiagMat (ha r)
  have hU :
      ((List.ofFn fun s : Fin q ↦ finUnitUpperBidiagMat (b s)).reverse.prod).IsTotallyNonneg := by
    refine isTotallyNonneg_list_prod _ fun M hM ↦ ?_
    rw [List.mem_reverse, List.mem_ofFn] at hM
    obtain ⟨s, rfl⟩ := hM
    exact isTotallyNonneg_finUnitUpperBidiagMat (hb s)
  exact (hL.mul (IsTotallyNonneg.diagonal hd)).mul hU

theorem det_finPosBidiagProd_pos {n p q : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (a : Fin p → Fin n → R) {d : Fin n → R} (hd : ∀ i, 0 < d i)
    (b : Fin q → Fin n → R) : 0 < (finPosBidiagProd a d b).det := by
  rw [det_finPosBidiagProd]
  exact Finset.prod_pos fun i _ ↦ hd i

private lemma compoundMatrix_list_prod {n k : ℕ} {R : Type*} [CommRing R]
    (L : List (Matrix (Fin n) (Fin n) R)) :
    compoundMatrix k L.prod = (L.map (compoundMatrix k)).prod := by
  induction L with
  | nil => simp [compoundMatrix_one]
  | cons M Ms ih => rw [List.prod_cons, List.map_cons, List.prod_cons, compoundMatrix_mul, ih]

private lemma list_prod_nonneg_and_diag_pos {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (L : List (Matrix ι ι R))
    (hL : ∀ M ∈ L, (∀ i j, 0 ≤ M i j) ∧ ∀ i, 0 < M i i) :
    (∀ i j, 0 ≤ L.prod i j) ∧ (∀ i, 0 < L.prod i i) ∧
      ∀ M ∈ L, ∀ i j, 0 < M i j → 0 < L.prod i j := by
  induction L with
  | nil =>
    refine ⟨fun i j ↦ by by_cases h : i = j <;> simp [h], fun i ↦ by simp, fun _ h ↦ by cases h⟩
  | cons X Xs ih =>
    obtain ⟨hX_nn, hX_diag⟩ := hL X List.mem_cons_self
    obtain ⟨hXs_nn, hXs_diag, hXs_mem⟩ := ih fun N hN ↦ hL N (List.mem_cons_of_mem X hN)
    have hnn : ∀ i j, 0 ≤ (X * Xs.prod) i j := fun i j ↦
      Finset.sum_nonneg fun l _ ↦ mul_nonneg (hX_nn i l) (hXs_nn l j)
    have hdiag : ∀ i, 0 < (X * Xs.prod) i i := fun i ↦ by
      rw [Matrix.mul_apply]
      exact Finset.sum_pos' (fun l _ ↦ mul_nonneg (hX_nn i l) (hXs_nn l i))
        ⟨i, Finset.mem_univ i, mul_pos (hX_diag i) (hXs_diag i)⟩
    refine ⟨by simpa [List.prod_cons] using hnn, by simpa [List.prod_cons] using hdiag, ?_⟩
    intro M hM i j hMij
    rw [List.prod_cons, Matrix.mul_apply]
    rcases List.mem_cons.mp hM with rfl | hM'
    · exact Finset.sum_pos' (fun l _ ↦ mul_nonneg (hX_nn i l) (hXs_nn l j))
        ⟨j, Finset.mem_univ j, mul_pos hMij (hXs_diag j)⟩
    · exact Finset.sum_pos' (fun l _ ↦ mul_nonneg (hX_nn i l) (hXs_nn l j))
        ⟨i, Finset.mem_univ i, mul_pos (hX_diag i) (hXs_mem M hM' i j hMij)⟩

private lemma plucker_step_reachable {n k : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {M : Matrix (PluckerIdx n k) (PluckerIdx n k) R}
    (hnn : ∀ I J, 0 ≤ M I J) (hdiag : ∀ I, 0 < M I I)
    (hup : ∀ I J : PluckerIdx n k, ∀ r₀ : Fin k,
      (∀ r ≠ r₀, I.emb r = J.emb r) → (J.emb r₀).val = (I.emb r₀).val + 1 → 0 < M I J)
    (hdown : ∀ I J : PluckerIdx n k, ∀ r₀ : Fin k,
      (∀ r ≠ r₀, I.emb r = J.emb r) → (I.emb r₀).val = (J.emb r₀).val + 1 → 0 < M I J) :
    M.IsIrreducible := by
  classical
  rw [isIrreducible_iff_exists_pow_pos hnn]
  let dist : PluckerIdx n k → PluckerIdx n k → ℕ :=
    fun I J ↦ ∑ r : Fin k, Int.natAbs ((I.emb r : ℤ) - (J.emb r : ℤ))
  have hdist_step : ∀ {I I' J : PluckerIdx n k} {r₀ : Fin k},
      (∀ r ≠ r₀, I.emb r = I'.emb r) →
      Int.natAbs ((I.emb r₀ : ℤ) - (J.emb r₀ : ℤ)) =
        Int.natAbs ((I'.emb r₀ : ℤ) - (J.emb r₀ : ℤ)) + 1 →
      dist I J = dist I' J + 1 := by
    intro I I' J r₀ hagree hterm
    simp only [dist]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ r₀),
      Finset.sum_congr rfl fun r hr ↦ by rw [hagree r (Finset.ne_of_mem_erase hr)]]
    omega
  have hreach : ∀ d : ℕ, ∀ I J : PluckerIdx n k, dist I J = d →
      ∃ m > 0, 0 < (M ^ m) I J := by
    intro d
    induction d with
    | zero =>
      intro I J hd
      have hall : ∀ r : Fin k, I.emb r = J.emb r := fun r ↦ by
        have hr0 := (Finset.sum_eq_zero_iff.mp hd) r (Finset.mem_univ r)
        have hsub := Int.natAbs_eq_zero.mp hr0
        exact Fin.ext (by omega)
      have heq : I = J := Subtype.ext <| Finset.ext fun x ↦ by
        change x ∈ (I.val : Set (Fin n)) ↔ x ∈ (J.val : Set (Fin n))
        rw [← PluckerIdx.range_emb, ← PluckerIdx.range_emb]
        exact ⟨fun ⟨r, h⟩ ↦ ⟨r, h ▸ (hall r).symm⟩, fun ⟨r, h⟩ ↦ ⟨r, h ▸ hall r⟩⟩
      subst heq; exact ⟨1, Nat.one_pos, by simpa using hdiag I⟩
    | succ d ih =>
      intro I J hd
      have hne : ∃ r : Fin k, I.emb r ≠ J.emb r := by
        by_contra hall; push Not at hall
        have : dist I J = 0 := Finset.sum_eq_zero fun r _ ↦ by simp [hall r]
        omega
      have hstep_to : ∀ (I' : PluckerIdx n k), 0 < M I I' → dist I J = dist I' J + 1 →
          ∃ m > 0, 0 < (M ^ m) I J := fun I' hstep_pos hdiff ↦ by
        obtain ⟨m, hm, hmpos⟩ := ih I' J (by omega)
        refine ⟨1 + m, by omega, ?_⟩
        rw [pow_add, pow_one, Matrix.mul_apply]
        exact Finset.sum_pos' (fun K _ ↦ mul_nonneg (hnn I K) (pow_apply_nonneg hnn m K J))
          ⟨I', Finset.mem_univ I', mul_pos hstep_pos hmpos⟩
      by_cases hlt : ∃ r : Fin k, I.emb r < J.emb r
      · let S := Finset.univ.filter fun r : Fin k ↦ I.emb r < J.emb r
        have hS : S.Nonempty :=
          let ⟨r, hr⟩ := hlt; ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
        let r₀ : Fin k := S.max' hS
        have hr₀_lt : I.emb r₀ < J.emb r₀ := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
        have hmax : ∀ r : Fin k, r₀ < r → J.emb r ≤ I.emb r := fun r hr ↦ by
          by_contra hnot; push Not at hnot
          have := Finset.le_max' S r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hnot⟩)
          exact not_lt_of_ge this hr
        let v : Fin n := ⟨(I.emb r₀).val + 1, by
          have := (J.emb r₀).isLt; have : (I.emb r₀).val < (J.emb r₀).val := hr₀_lt; omega⟩
        let f : Fin k → Fin n := Function.update I.emb r₀ v
        have hf_mono : StrictMono f := fun a b hab ↦ by
          by_cases ha : a = r₀
          · subst ha
            simp only [f, Function.update_self, Function.update_of_ne (ne_of_gt hab)]
            have h1 : (I.emb r₀).val < (J.emb r₀).val := hr₀_lt
            have h2 : (J.emb r₀).val < (J.emb b).val := J.emb.strictMono hab
            have h3 : (J.emb b).val ≤ (I.emb b).val := hmax b hab
            change (I.emb r₀).val + 1 < (I.emb b).val; omega
          · by_cases hb : b = r₀
            · subst hb
              simp only [f, Function.update_self, Function.update_of_ne ha]
              have h1 : (I.emb a).val < (I.emb r₀).val := I.emb.strictMono hab
              change (I.emb a).val < (I.emb r₀).val + 1; omega
            · simp only [f, Function.update_of_ne ha, Function.update_of_ne hb]
              exact I.emb.strictMono hab
        obtain ⟨I', hI'⟩ := strictMono_eq_pluckerEmb f hf_mono
        have hagree : ∀ r ≠ r₀, I.emb r = I'.emb r := fun r hr ↦ by
          have hval := congrFun hI' r; simpa [f, Function.update_of_ne hr] using hval.symm
        have hstep : (I'.emb r₀).val = (I.emb r₀).val + 1 := by
          have hval := congrFun hI' r₀
          simp only [f, Function.update_self] at hval
          rw [hval]
        exact hstep_to I' (hup I I' r₀ hagree hstep) <| hdist_step hagree (by
          have : (I.emb r₀).val < (J.emb r₀).val := hr₀_lt; omega)
      · push Not at hlt
        let S := Finset.univ.filter fun r : Fin k ↦ J.emb r < I.emb r
        have hS : S.Nonempty := let ⟨r, hr⟩ := hne
          ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, lt_of_le_of_ne (hlt r) hr.symm⟩⟩
        let r₀ : Fin k := S.min' hS
        have hr₀_gt : J.emb r₀ < I.emb r₀ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
        have hmin : ∀ r : Fin k, r < r₀ → I.emb r = J.emb r := fun r hr ↦ by
          apply le_antisymm _ (hlt r)
          by_contra hnot; push Not at hnot
          have := Finset.min'_le S r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hnot⟩)
          exact not_lt_of_ge this hr
        let v : Fin n := ⟨(I.emb r₀).val - 1, by have := (I.emb r₀).isLt; omega⟩
        let f : Fin k → Fin n := Function.update I.emb r₀ v
        have hf_mono : StrictMono f := fun a b hab ↦ by
          by_cases ha : a = r₀
          · subst ha
            simp only [f, Function.update_self, Function.update_of_ne (ne_of_gt hab)]
            have h1 : (I.emb r₀).val < (I.emb b).val := I.emb.strictMono hab
            change (I.emb r₀).val - 1 < (I.emb b).val; omega
          · by_cases hb : b = r₀
            · subst hb
              simp only [f, Function.update_self, Function.update_of_ne ha]
              have h1 : (J.emb a).val < (J.emb r₀).val := J.emb.strictMono hab
              have h2 : (J.emb r₀).val < (I.emb r₀).val := hr₀_gt
              change (I.emb a).val < (I.emb r₀).val - 1; rw [hmin a hab]; omega
            · simp only [f, Function.update_of_ne ha, Function.update_of_ne hb]
              exact I.emb.strictMono hab
        obtain ⟨I', hI'⟩ := strictMono_eq_pluckerEmb f hf_mono
        have hagree : ∀ r ≠ r₀, I.emb r = I'.emb r := fun r hr ↦ by
          have hval := congrFun hI' r; simpa [f, Function.update_of_ne hr] using hval.symm
        have hstep : (I.emb r₀).val = (I'.emb r₀).val + 1 := by
          have hval := congrFun hI' r₀
          simp only [f, Function.update_self] at hval
          have : (J.emb r₀).val < (I.emb r₀).val := hr₀_gt; rw [hval]; dsimp [v]; omega
        exact hstep_to I' (hdown I I' r₀ hagree hstep) <| hdist_step hagree (by
          have : (J.emb r₀).val < (I.emb r₀).val := hr₀_gt; omega)
  exact fun I J ↦ hreach (dist I J) I J rfl

/-- A product of unit bidiagonal matrices (with nonnegative off-diagonal entries) and positive
diagonal matrices is totally nonnegative. -/
theorem isTotallyNonneg_listProd_unitBidiag {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (L : List (Matrix (Fin n) (Fin n) R))
    (hL : ∀ M ∈ L,
      (∃ a : Fin n → R, (∀ j, j.val + 1 < n → 0 ≤ a j) ∧ M = finUnitLowerBidiagMat a) ∨
      (∃ b : Fin n → R, (∀ i, i.val + 1 < n → 0 ≤ b i) ∧ M = finUnitUpperBidiagMat b) ∨
      (∃ d : Fin n → R, (∀ i, 0 < d i) ∧ M = diagonal d)) :
    L.prod.IsTotallyNonneg := by
  refine isTotallyNonneg_list_prod L fun M hM ↦ ?_
  rcases hL M hM with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨d, hd, rfl⟩
  · exact isTotallyNonneg_finUnitLowerBidiagMat ha
  · exact isTotallyNonneg_finUnitUpperBidiagMat hb
  · exact IsTotallyNonneg.diagonal fun i ↦ (hd i).le

/-- A product of unit bidiagonal matrices and positive diagonal matrices has strictly positive
determinant. -/
theorem det_listProd_unitBidiag_pos {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (L : List (Matrix (Fin n) (Fin n) R))
    (hL : ∀ M ∈ L,
      (∃ a : Fin n → R, (∀ j, j.val + 1 < n → 0 ≤ a j) ∧ M = finUnitLowerBidiagMat a) ∨
      (∃ b : Fin n → R, (∀ i, i.val + 1 < n → 0 ≤ b i) ∧ M = finUnitUpperBidiagMat b) ∨
      (∃ d : Fin n → R, (∀ i, 0 < d i) ∧ M = diagonal d)) :
    0 < L.prod.det := by
  induction L with
  | nil => simp
  | cons M Ms ih =>
    rw [List.prod_cons, det_mul]
    have hM : 0 < M.det := by
      rcases hL M List.mem_cons_self with ⟨a, _, rfl⟩ | ⟨b, _, rfl⟩ | ⟨d, hd, rfl⟩
      · simp
      · simp
      · rw [det_diagonal]; exact Finset.prod_pos fun i _ ↦ hd i
    exact mul_pos hM (ih fun N hN ↦ hL N (List.mem_cons_of_mem M hN))

/-- For any list of nonnegative unit bidiagonal and positive diagonal factors containing at least
one strictly positive lower bidiagonal factor and one strictly positive upper bidiagonal factor,
every compound matrix `compoundMatrix k L.prod` is irreducible. -/
theorem isIrreducible_compoundMatrix_listProd_unitBidiag {n : ℕ} {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] (L : List (Matrix (Fin n) (Fin n) R))
    (hL : ∀ M ∈ L,
      (∃ a : Fin n → R, (∀ j, j.val + 1 < n → 0 ≤ a j) ∧ M = finUnitLowerBidiagMat a) ∨
      (∃ b : Fin n → R, (∀ i, i.val + 1 < n → 0 ≤ b i) ∧ M = finUnitUpperBidiagMat b) ∨
      (∃ d : Fin n → R, (∀ i, 0 < d i) ∧ M = diagonal d))
    (hlow : ∃ a : Fin n → R, (∀ j, j.val + 1 < n → 0 < a j) ∧ finUnitLowerBidiagMat a ∈ L)
    (hupp : ∃ b : Fin n → R, (∀ i, i.val + 1 < n → 0 < b i) ∧ finUnitUpperBidiagMat b ∈ L)
    (k : ℕ) : (compoundMatrix k L.prod).IsIrreducible := by
  rw [compoundMatrix_list_prod]
  have hfactors : ∀ M ∈ L.map (compoundMatrix k),
      (∀ I J, 0 ≤ M I J) ∧ ∀ I, 0 < M I I := by
    intro M hM
    rw [List.mem_map] at hM
    obtain ⟨X, hX, rfl⟩ := hM
    rcases hL X hX with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨d, hd, rfl⟩
    · exact ⟨fun I J ↦ isTotallyNonneg_finUnitLowerBidiagMat ha I.emb.strictMono J.emb.strictMono,
        fun I ↦ by simp⟩
    · exact ⟨fun I J ↦ isTotallyNonneg_finUnitUpperBidiagMat hb I.emb.strictMono J.emb.strictMono,
        fun I ↦ by simp⟩
    · refine ⟨fun I J ↦ (IsTotallyNonneg.diagonal fun i ↦ (hd i).le)
        I.emb.strictMono J.emb.strictMono, fun I ↦ ?_⟩
      rw [compoundMatrix_diagonal, diagonal_apply_eq]
      exact Finset.prod_pos fun x _ ↦ hd x
  obtain ⟨hnn, hdiag, hmem⟩ := list_prod_nonneg_and_diag_pos _ hfactors
  obtain ⟨a₀, ha₀, ha₀_mem⟩ := hlow
  obtain ⟨b₀, hb₀, hb₀_mem⟩ := hupp
  refine plucker_step_reachable hnn hdiag ?_ ?_
  · intro I J r₀ hagree hstep
    refine hmem _ (List.mem_map_of_mem hb₀_mem) I J ?_
    rw [compoundMatrix_finUnitUpperBidiagMat_upStep b₀ hagree hstep]
    exact hb₀ (I.emb r₀) (by have := (J.emb r₀).isLt; omega)
  · intro I J r₀ hagree hstep
    refine hmem _ (List.mem_map_of_mem ha₀_mem) I J ?_
    rw [compoundMatrix_finUnitLowerBidiagMat_downStep a₀ hagree hstep]
    exact ha₀ (J.emb r₀) (by have := (I.emb r₀).isLt; omega)

/-- Every compound matrix of a qualifying bidiagonal/diagonal factor list product is primitive. -/
theorem isPrimitive_compoundMatrix_listProd_unitBidiag {n : ℕ} {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] (L : List (Matrix (Fin n) (Fin n) R))
    (hL : ∀ M ∈ L,
      (∃ a : Fin n → R, (∀ j, j.val + 1 < n → 0 ≤ a j) ∧ M = finUnitLowerBidiagMat a) ∨
      (∃ b : Fin n → R, (∀ i, i.val + 1 < n → 0 ≤ b i) ∧ M = finUnitUpperBidiagMat b) ∨
      (∃ d : Fin n → R, (∀ i, 0 < d i) ∧ M = diagonal d))
    (hlow : ∃ a : Fin n → R, (∀ j, j.val + 1 < n → 0 < a j) ∧ finUnitLowerBidiagMat a ∈ L)
    (hupp : ∃ b : Fin n → R, (∀ i, i.val + 1 < n → 0 < b i) ∧ finUnitUpperBidiagMat b ∈ L)
    (k : ℕ) : (compoundMatrix k L.prod).IsPrimitive :=
  PaperLib.Matrix.IsIrreducible.isPrimitive_of_diag_pos
    (isIrreducible_compoundMatrix_listProd_unitBidiag L hL hlow hupp k)
    fun I ↦ (isTotallyNonneg_listProd_unitBidiag L hL).principalMinor_pos_of_det_pos
      (det_listProd_unitBidiag_pos L hL) I.emb.strictMono

/-- Any product (in arbitrary cyclic or interleaved order) of nonnegative unit bidiagonal and
positive diagonal matrices containing at least one strictly positive lower bidiagonal factor and
one strictly positive upper bidiagonal factor is oscillatory. -/
theorem isOscillatory_listProd_unitBidiag {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (L : List (Matrix (Fin n) (Fin n) R))
    (hL : ∀ M ∈ L,
      (∃ a : Fin n → R, (∀ j, j.val + 1 < n → 0 ≤ a j) ∧ M = finUnitLowerBidiagMat a) ∨
      (∃ b : Fin n → R, (∀ i, i.val + 1 < n → 0 ≤ b i) ∧ M = finUnitUpperBidiagMat b) ∨
      (∃ d : Fin n → R, (∀ i, 0 < d i) ∧ M = diagonal d))
    (hlow : ∃ a : Fin n → R, (∀ j, j.val + 1 < n → 0 < a j) ∧ finUnitLowerBidiagMat a ∈ L)
    (hupp : ∃ b : Fin n → R, (∀ i, i.val + 1 < n → 0 < b i) ∧ finUnitUpperBidiagMat b ∈ L) :
    L.prod.IsOscillatory := by
  rw [isOscillatory_iff_forall_compoundMatrix_isPrimitive
    (isTotallyNonneg_listProd_unitBidiag L hL)]
  intro k _ _
  exact isPrimitive_compoundMatrix_listProd_unitBidiag L hL hlow hupp k

/-- Every diagonal entry of the `k`-th compound matrix of a positive bidiagonal factorization
is strictly positive. -/
theorem compoundMatrix_finPosBidiagProd_diag_pos {n p q : ℕ} {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] {a : Fin p → Fin n → R} {d : Fin n → R}
    {b : Fin q → Fin n → R} (ha : ∀ r j, j.val + 1 < n → 0 ≤ a r j) (hd : ∀ i, 0 < d i)
    (hb : ∀ s i, i.val + 1 < n → 0 ≤ b s i) (k : ℕ) (I : PluckerIdx n k) :
    0 < compoundMatrix k (finPosBidiagProd a d b) I I :=
  (isTotallyNonneg_finPosBidiagProd ha (fun i ↦ (hd i).le) hb).principalMinor_pos_of_det_pos
    (det_finPosBidiagProd_pos a hd b) I.emb.strictMono

/-- For any finite positive bidiagonal product with `p ≥ 1` and `q ≥ 1`, every compound matrix
`compoundMatrix k (finPosBidiagProd a d b)` is irreducible. -/
theorem isIrreducible_compoundMatrix_finPosBidiagProd {n p q : ℕ} {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] (hp : 0 < p) (hq : 0 < q)
    {a : Fin p → Fin n → R} {d : Fin n → R} {b : Fin q → Fin n → R}
    (ha : ∀ r j, j.val + 1 < n → 0 < a r j) (hd : ∀ i, 0 < d i)
    (hb : ∀ s i, i.val + 1 < n → 0 < b s i) (k : ℕ) :
    (compoundMatrix k (finPosBidiagProd a d b)).IsIrreducible := by
  let Lfac : List (Matrix (Fin n) (Fin n) R) :=
    (List.ofFn fun r : Fin p ↦ finUnitLowerBidiagMat (a r)) ++ [diagonal d] ++
      (List.ofFn fun s : Fin q ↦ finUnitUpperBidiagMat (b s)).reverse
  have hprod_eq : finPosBidiagProd a d b = Lfac.prod := by
    simp [Lfac, finPosBidiagProd_def, List.prod_append, mul_assoc]
  rw [hprod_eq]
  refine isIrreducible_compoundMatrix_listProd_unitBidiag Lfac ?_ ?_ ?_ k
  · intro X hX
    simp only [Lfac, List.mem_append, List.mem_singleton, List.mem_reverse, List.mem_ofFn] at hX
    rcases hX with (⟨r, rfl⟩ | rfl) | ⟨s, rfl⟩
    · exact Or.inl ⟨a r, fun j hj ↦ (ha r j hj).le, rfl⟩
    · exact Or.inr (Or.inr ⟨d, hd, rfl⟩)
    · exact Or.inr (Or.inl ⟨b s, fun i hi ↦ (hb s i hi).le, rfl⟩)
  · refine ⟨a ⟨0, hp⟩, ha ⟨0, hp⟩, ?_⟩
    simp only [Lfac, List.mem_append, List.mem_ofFn]
    exact Or.inl (Or.inl ⟨⟨0, hp⟩, rfl⟩)
  · refine ⟨b ⟨0, hq⟩, hb ⟨0, hq⟩, ?_⟩
    simp only [Lfac, List.mem_append, List.mem_reverse, List.mem_ofFn]
    exact Or.inr ⟨⟨0, hq⟩, rfl⟩

/-- Every compound matrix of a finite positive bidiagonal product with `p ≥ 1`, `q ≥ 1` is
primitive. -/
theorem isPrimitive_compoundMatrix_finPosBidiagProd {n p q : ℕ} {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] (hp : 0 < p) (hq : 0 < q)
    {a : Fin p → Fin n → R} {d : Fin n → R} {b : Fin q → Fin n → R}
    (ha : ∀ r j, j.val + 1 < n → 0 < a r j) (hd : ∀ i, 0 < d i)
    (hb : ∀ s i, i.val + 1 < n → 0 < b s i) (k : ℕ) :
    (compoundMatrix k (finPosBidiagProd a d b)).IsPrimitive :=
  PaperLib.Matrix.IsIrreducible.isPrimitive_of_diag_pos
    (isIrreducible_compoundMatrix_finPosBidiagProd hp hq ha hd hb k)
    (compoundMatrix_finPosBidiagProd_diag_pos (fun r j hj ↦ (ha r j hj).le) hd
      (fun s i hi ↦ (hb s i hi).le) k)

/-- Every finite positive bidiagonal product with `p ≥ 1` lower factors and `q ≥ 1` upper factors
is oscillatory. -/
theorem isOscillatory_finPosBidiagProd {n p q : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (hp : 0 < p) (hq : 0 < q)
    {a : Fin p → Fin n → R} {d : Fin n → R} {b : Fin q → Fin n → R}
    (ha : ∀ r j, j.val + 1 < n → 0 < a r j) (hd : ∀ i, 0 < d i)
    (hb : ∀ s i, i.val + 1 < n → 0 < b s i) :
    (finPosBidiagProd a d b).IsOscillatory := by
  rw [isOscillatory_iff_forall_compoundMatrix_isPrimitive
    (isTotallyNonneg_finPosBidiagProd (fun r j hj ↦ (ha r j hj).le) (fun i ↦ (hd i).le)
      (fun s i hi ↦ (hb s i hi).le))]
  intro k _ _
  exact isPrimitive_compoundMatrix_finPosBidiagProd hp hq ha hd hb k

private lemma submatrix_castSucc_mul_of_lower {n : ℕ} {R : Type*} [CommRing R]
    {X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hX : X.BlockTriangular OrderDual.toDual) :
    (X * Y).submatrix Fin.castSucc Fin.castSucc =
      X.submatrix Fin.castSucc Fin.castSucc * Y.submatrix Fin.castSucc Fin.castSucc := by
  ext i j
  simp only [submatrix_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
  have hzero : X i.castSucc (Fin.last n) = 0 :=
    hX (show i.castSucc < Fin.last n from Fin.castSucc_lt_last i)
  simp [hzero]

private lemma submatrix_castSucc_mul_of_upper {n : ℕ} {R : Type*} [CommRing R]
    {X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hY : Y.IsUpperTriangular) :
    (X * Y).submatrix Fin.castSucc Fin.castSucc =
      X.submatrix Fin.castSucc Fin.castSucc * Y.submatrix Fin.castSucc Fin.castSucc := by
  ext i j
  simp only [submatrix_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
  have hzero : Y (Fin.last n) j.castSucc = 0 :=
    hY (show j.castSucc < Fin.last n from Fin.castSucc_lt_last j)
  simp [hzero]

private lemma blockTriangular_list_prod {n : ℕ} {R : Type*} [CommRing R] {α : Type*}
    [LinearOrder α] {b : Fin n → α} (L : List (Matrix (Fin n) (Fin n) R))
    (hL : ∀ M ∈ L, M.BlockTriangular b) : L.prod.BlockTriangular b := by
  induction L with
  | nil => exact blockTriangular_one
  | cons M Ms ih =>
    rw [List.prod_cons]
    exact (hL M List.mem_cons_self).mul (ih fun N hN ↦ hL N (List.mem_cons_of_mem M hN))

private lemma submatrix_castSucc_list_prod_lower {n : ℕ} {R : Type*} [CommRing R]
    (L : List (Matrix (Fin (n + 1)) (Fin (n + 1)) R))
    (hL : ∀ M ∈ L, M.BlockTriangular OrderDual.toDual) :
    L.prod.submatrix Fin.castSucc Fin.castSucc =
      (L.map fun M ↦ M.submatrix Fin.castSucc Fin.castSucc).prod := by
  induction L with
  | nil => ext i j; simp [Matrix.one_apply]
  | cons M Ms ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons,
      submatrix_castSucc_mul_of_lower (hL M List.mem_cons_self),
      ih fun N hN ↦ hL N (List.mem_cons_of_mem M hN)]

private lemma submatrix_castSucc_list_prod_upper {n : ℕ} {R : Type*} [CommRing R]
    (L : List (Matrix (Fin (n + 1)) (Fin (n + 1)) R))
    (hL : ∀ M ∈ L, M.IsUpperTriangular) :
    L.prod.submatrix Fin.castSucc Fin.castSucc =
      (L.map fun M ↦ M.submatrix Fin.castSucc Fin.castSucc).prod := by
  induction L with
  | nil => ext i j; simp [Matrix.one_apply]
  | cons M Ms ih =>
    have hMs : Ms.prod.IsUpperTriangular :=
      blockTriangular_list_prod Ms fun N hN ↦ hL N (List.mem_cons_of_mem M hN)
    rw [List.prod_cons, List.map_cons, List.prod_cons, submatrix_castSucc_mul_of_upper hMs,
      ih fun N hN ↦ hL N (List.mem_cons_of_mem M hN)]

/-- The leading `n × n` principal submatrix of `finPosBidiagProd a d b` on `Fin (n + 1)` is the
finite bidiagonal product of the restricted parameters on `Fin n`. -/
theorem submatrix_castSucc_finPosBidiagProd {n p q : ℕ} {R : Type*} [CommRing R]
    (a : Fin p → Fin (n + 1) → R) (d : Fin (n + 1) → R) (b : Fin q → Fin (n + 1) → R) :
    (finPosBidiagProd a d b).submatrix Fin.castSucc Fin.castSucc =
      finPosBidiagProd (fun r j ↦ a r j.castSucc) (fun i ↦ d i.castSucc)
        (fun s i ↦ b s i.castSucc) := by
  rw [finPosBidiagProd_def, finPosBidiagProd_def]
  have hLtri : ∀ M ∈ List.ofFn (fun r : Fin p ↦ finUnitLowerBidiagMat (a r)),
      M.BlockTriangular OrderDual.toDual := by
    intro M hM; rw [List.mem_ofFn] at hM; obtain ⟨r, rfl⟩ := hM
    exact isLowerTriangular_finUnitLowerBidiagMat (a r)
  have hUtri : ∀ M ∈ (List.ofFn fun s : Fin q ↦ finUnitUpperBidiagMat (b s)).reverse,
      M.IsUpperTriangular := by
    intro M hM; rw [List.mem_reverse, List.mem_ofFn] at hM; obtain ⟨s, rfl⟩ := hM
    exact isUpperTriangular_finUnitUpperBidiagMat (b s)
  rw [submatrix_castSucc_mul_of_upper (blockTriangular_list_prod _ hUtri),
    submatrix_castSucc_mul_of_lower (blockTriangular_list_prod _ hLtri),
    submatrix_castSucc_list_prod_lower _ hLtri,
    submatrix_castSucc_list_prod_upper _ hUtri]
  have hD : (diagonal d).submatrix Fin.castSucc Fin.castSucc = diagonal (fun i ↦ d i.castSucc) := by
    ext i j; simp [diagonal_apply]
  rw [hD, List.map_ofFn, List.map_reverse, List.map_ofFn]
  simp [Function.comp_def, submatrix_castSucc_finUnitLowerBidiagMat,
    submatrix_castSucc_finUnitUpperBidiagMat]

/-- The leading `n × n` principal submatrix of a finite positive bidiagonal product on
`Fin (n + 1)` with `p ≥ 1` and `q ≥ 1` is oscillatory. -/
theorem isOscillatory_submatrix_castSucc_finPosBidiagProd {n p q : ℕ} {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] (hp : 0 < p) (hq : 0 < q)
    {a : Fin p → Fin (n + 1) → R} {d : Fin (n + 1) → R} {b : Fin q → Fin (n + 1) → R}
    (ha : ∀ r j, j.val + 1 < n + 1 → 0 < a r j) (hd : ∀ i, 0 < d i)
    (hb : ∀ s i, i.val + 1 < n + 1 → 0 < b s i) :
    ((finPosBidiagProd a d b).submatrix Fin.castSucc Fin.castSucc).IsOscillatory := by
  rw [submatrix_castSucc_finPosBidiagProd]
  exact isOscillatory_finPosBidiagProd hp hq
    (fun r j hj ↦ ha r j.castSucc (by simp))
    (fun i ↦ hd i.castSucc)
    (fun s i hi ↦ hb s i.castSucc (by simp))

/-- Concrete `3 × 3` witness: `L(1, 1) * I * U(1, 1) = ![![1, 1, 0], ![1, 2, 1], ![0, 1, 2]]`
is oscillatory (and its cyclic shift `U(1, 1) * L(1, 1)` is also oscillatory), yet is not
totally positive because its `(0, 2)` entry vanishes. -/
theorem exists_oscillatory_not_totallyPositive_bidiag_fin_three :
    let a : Fin 1 → Fin 3 → ℤ := fun _ _ ↦ 1
    let d : Fin 3 → ℤ := fun _ ↦ 1
    let b : Fin 1 → Fin 3 → ℤ := fun _ _ ↦ 1
    let A : Matrix (Fin 3) (Fin 3) ℤ := finPosBidiagProd a d b
    A = of ![![1, 1, 0], ![1, 2, 1], ![0, 1, 2]] ∧ A.IsOscillatory ∧ ¬ A.IsTotallyPositive ∧
      (finUnitUpperBidiagMat (b 0) * finUnitLowerBidiagMat (a 0)).IsOscillatory := by
  intro a d b A
  have hA_eq : A = of ![![1, 1, 0], ![1, 2, 1], ![0, 1, 2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, finPosBidiagProd_def, Matrix.mul_apply, Fin.sum_univ_three, a, d, b]
  have hOsc : A.IsOscillatory :=
    isOscillatory_finPosBidiagProd Nat.one_pos Nat.one_pos
      (fun _ _ _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) (fun _ _ _ ↦ zero_lt_one)
  have hnotTP : ¬ A.IsTotallyPositive := fun hTP ↦ by
    have h02 := hTP.entry_pos (0 : Fin 3) (2 : Fin 3)
    rw [hA_eq] at h02; simp at h02
  have hcyc : (finUnitUpperBidiagMat (b 0) * finUnitLowerBidiagMat (a 0)).IsOscillatory := by
    have hprod : finUnitUpperBidiagMat (b 0) * finUnitLowerBidiagMat (a 0) =
        ([finUnitUpperBidiagMat (b 0),
          finUnitLowerBidiagMat (a 0)] : List (Matrix (Fin 3) (Fin 3) ℤ)).prod :=
      by simp
    rw [hprod]
    refine isOscillatory_listProd_unitBidiag _ ?_ ⟨a 0, fun _ _ ↦ zero_lt_one, by simp⟩
      ⟨b 0, fun _ _ ↦ zero_lt_one, by simp⟩
    intro M hM
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl
    · exact Or.inr (Or.inl ⟨b 0, fun _ _ ↦ zero_le_one, rfl⟩)
    · exact Or.inl ⟨a 0, fun _ _ ↦ zero_le_one, rfl⟩
  exact ⟨hA_eq, hOsc, hnotTP, hcyc⟩

end PosBidiagProd

end Matrix
