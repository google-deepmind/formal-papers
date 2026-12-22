module

public import PaperLib.Algebra.Lie.Sandwich.Basic
import TauCeti.Algebra.Lie.Symplectic.Basic

/-!
# Absence of Sandwich Elements in Classical Symplectic and Orthogonal Lie Algebras

This module proves, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), that
over any field `F` with `(2 : F) ≠ 0`, the classical symplectic Lie algebras `sp l F` and
orthogonal Lie algebras `skewAdjointMatricesLieSubalgebra (Matrix.diagonal ε)` (for nowhere-
vanishing `ε`), `so' p q F`, `so n F`, `typeD l F`, and `typeB l F` contain no nonzero elements
with square-zero adjoint action and hence no sandwich elements (under the sharp index-cardinality
bound `card ≠ 2` for `diagonal ε`, `so'`, and `so`, equivalently `Fintype.card l ≠ 1` for `typeD`,
and unconditionally on `l` for `typeB`), together with general sharpness theorems showing that both
the index-cardinality condition and `(2 : F) ≠ 0` are essential (plus private non-vacuity and
concrete witness checks over `ℚ` and `ZMod 2`).

## Main results

* `PaperLib.LieAlgebra.Symplectic.not_isAdSquareZero_sp`,
  `PaperLib.LieAlgebra.Symplectic.not_isSandwich_sp`:
  absence of nonzero square-zero adjoint and sandwich elements in `sp l F` when `(2 : F) ≠ 0`.
* `PaperLib.LieAlgebra.Orthogonal.not_isAdSquareZero_skewAdjoint_diagonal`,
  `PaperLib.LieAlgebra.Orthogonal.not_isSandwich_skewAdjoint_diagonal`,
  `PaperLib.LieAlgebra.Orthogonal.not_isAdSquareZero_so'`,
  `PaperLib.LieAlgebra.Orthogonal.not_isSandwich_so'`,
  `PaperLib.LieAlgebra.Orthogonal.not_isAdSquareZero_so`,
  `PaperLib.LieAlgebra.Orthogonal.not_isSandwich_so`,
  `PaperLib.LieAlgebra.Orthogonal.not_isAdSquareZero_typeD`,
  `PaperLib.LieAlgebra.Orthogonal.not_isSandwich_typeD`,
  `PaperLib.LieAlgebra.Orthogonal.not_isAdSquareZero_typeB`,
  `PaperLib.LieAlgebra.Orthogonal.not_isSandwich_typeB`:
  absence of nonzero square-zero adjoint and sandwich elements in
  `skewAdjointMatricesLieSubalgebra (Matrix.diagonal ε)` (`Fintype.card α ≠ 2`), `so' p q F`
  (`Fintype.card p + Fintype.card q ≠ 2`), `so n F` (`Fintype.card n ≠ 2`), `typeD l F`
  (`Fintype.card l ≠ 1`), and `typeB l F` (unconditional on `l`) when `(2 : F) ≠ 0`.
* `PaperLib.LieAlgebra.Symplectic.exists_isSandwich_sp_of_two_eq_zero`,
  `PaperLib.LieAlgebra.Symplectic.exists_isAdSquareZero_sp_of_two_eq_zero`,
  `PaperLib.LieAlgebra.Orthogonal.isLieAbelian_so_of_card_eq_two`,
  `PaperLib.LieAlgebra.Orthogonal.nontrivial_so_of_card_eq_two`,
  `PaperLib.LieAlgebra.Orthogonal.exists_isSandwich_so_of_card_eq_two`:
  general sharpness theorems showing that `(2 : F) ≠ 0` is sharp for `sp` (when `Fintype.card l = 1`
  and `(2 : R) = 0` over a nontrivial commutative ring `R`) and `Fintype.card n ≠ 2` is sharp for
  `so`.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Springer-Verlag,
  New York, 1972, `doi:10.1007/978-1-4612-6398-2`.
* N. Bourbaki, *Lie Groups and Lie Algebras. Chapters 1–3*, Springer-Verlag, Berlin, 1998,
  `ISBN 3-540-64242-0`.
* A. I. Kostrikin, *Sandwiches in Lie algebras*, Mathematics of the USSR-Sbornik (1981),
  `doi:10.1070/sm1981v038n01abeh001042`.
* A. A. Premet, *Lie algebras without strong degeneration*, Mathematics of the USSR-Sbornik (1987),
  `doi:10.1070/sm1987v057n01abeh003060`.
* M. Itoh and T. Umeda, *On Central Elements in the Universal Enveloping Algebras of the
  Orthogonal Lie Algebras*, Compositio Mathematica (2001), `doi:10.1023/a:1017571403369`.
* Sandro Mattarei, *A sandwich in thin Lie algebras*, arXiv:2102.12662 (2021) (source licensed
  under CC BY 4.0).
-/

open LieAlgebra LieAlgebra.Symplectic LieAlgebra.Orthogonal Matrix

public section

namespace PaperLib.LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Matrix double-commutator helpers -/

section MatrixHelpers

private def doubleLieMatrix {α F : Type*} [Fintype α] [CommRing F]
    (M E : Matrix α α F) : Matrix α α F :=
  M * (M * E - E * M) - (M * E - E * M) * M

private lemma doubleLieMatrix_sub {α F : Type*} [Fintype α] [CommRing F]
    (M E₁ E₂ : Matrix α α F) :
    doubleLieMatrix M (E₁ - E₂) = doubleLieMatrix M E₁ - doubleLieMatrix M E₂ := by
  simp only [doubleLieMatrix, Matrix.mul_sub, Matrix.sub_mul]
  ext a b
  simp only [Matrix.sub_apply]
  ring

private lemma doubleLieMatrix_smul {α F : Type*} [Fintype α] [CommRing F]
    (M : Matrix α α F) (t : F) (E : Matrix α α F) :
    doubleLieMatrix M (t • E) = t • doubleLieMatrix M E := by
  simp only [doubleLieMatrix, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]

private lemma doubleLieMatrix_eq_zero_of_isAdSquareZero {α F : Type*}
    [DecidableEq α] [Fintype α] [CommRing F]
    {L : LieSubalgebra F (Matrix α α F)} {c : L} (hc : IsAdSquareZero F L c) (x : L) :
    doubleLieMatrix c.val x.val = 0 := by
  have h0 : ⁅c, ⁅c, x⁆⁆ = 0 := (isAdSquareZero_iff_forall_lie_lie_left.mp hc) x
  have hval : ((⁅c, ⁅c, x⁆⁆ : L) : Matrix α α F) = 0 := by rw [h0, ZeroMemClass.coe_zero]
  rw [LieSubalgebra.coe_bracket, LieSubalgebra.coe_bracket,
    LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket] at hval
  exact hval

private lemma doubleLieMatrix_single_apply {α F : Type*} [DecidableEq α] [Fintype α]
    [CommRing F] (M : Matrix α α F) (r s a b : α) :
    doubleLieMatrix M (Matrix.single r s (1 : F)) a b =
      (if b = s then (M * M) a r else 0) - 2 * (M a r * M s b) +
        (if a = r then (M * M) s b else 0) := by
  set E := Matrix.single r s (1 : F)
  have hM : doubleLieMatrix M E = (M * M) * E - (2 : F) • (M * E * M) + E * (M * M) := by
    rw [doubleLieMatrix, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc M M E,
      ← Matrix.mul_assoc M E M, Matrix.mul_assoc E M M, two_smul]
    ext u v
    simp only [Matrix.sub_apply, Matrix.add_apply]
    ring
  rw [hM]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 : ((M * M) * E) a b = if b = s then (M * M) a r else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single r
      (fun k _ hkr ↦ by simp [E, hkr.symm])
      (fun h ↦ (h (Finset.mem_univ r)).elim)]
    by_cases hbs : b = s
    · simp [E, hbs]
    · simp [E, hbs, Ne.symm hbs]
  have h2 : (M * E * M) a b = M a r * M s b := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single r
      (fun k _ hkr ↦ by simp [E, Matrix.mul_apply, hkr.symm])
      (fun h ↦ (h (Finset.mem_univ r)).elim)]
    rw [Matrix.mul_apply, Finset.sum_eq_single s
      (fun k _ hks ↦ by simp [E, hks.symm])
      (fun h ↦ (h (Finset.mem_univ s)).elim)]
    simp [E]
  have h3 : (E * (M * M)) a b = if a = r then (M * M) s b else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single s
      (fun k _ hks ↦ by simp [E, hks.symm])
      (fun h ↦ (h (Finset.mem_univ s)).elim)]
    by_cases har : a = r
    · simp [E, har]
    · simp [E, har, Ne.symm har]
  rw [h1, h2, h3]

end MatrixHelpers

/-! ### 2. Absence of sandwich elements in symplectic Lie algebras -/

namespace Symplectic

/-- Over any field `F` with `(2 : F) ≠ 0`, `sp l F` has no nonzero square-zero adjoint
elements. -/
theorem not_isAdSquareZero_sp {l F : Type*} [DecidableEq l] [Fintype l] [Field F]
    (h2 : (2 : F) ≠ 0) {c : sp l F} (hc : c ≠ 0) :
    ¬ IsAdSquareZero F (sp l F) c := by
  intro had
  obtain ⟨hQsym, hRsym, hSneg⟩ := (Matrix.mem_symplecticLieAlgebra_iff c.val).mp c.property
  -- Step 1: Lower-left block `R` vanishes.
  have hR : ∀ i j : l, c.val (.inr i) (.inl j) = 0 := by
    intro i j
    have h0 := congrFun (congrFun (doubleLieMatrix_eq_zero_of_isAdSquareZero had
      ⟨Matrix.single (.inl i) (.inr i) (1 : F), Matrix.single_inl_inr_mem_sp i⟩)
      (.inr j)) (.inl j)
    rw [doubleLieMatrix_single_apply] at h0
    simp only [reduceCtorEq, ↓reduceIte, zero_sub, add_zero, Matrix.zero_apply, neg_eq_zero] at h0
    have hsq : c.val (.inr j) (.inl i) * c.val (.inr i) (.inl j) = 0 :=
      (mul_eq_zero.mp h0).resolve_left h2
    rw [hRsym j i] at hsq
    exact mul_self_eq_zero.mp hsq
  -- Step 2: Upper-right block `Q` vanishes.
  have hQ : ∀ i j : l, c.val (.inl i) (.inr j) = 0 := by
    intro i j
    have h0 := congrFun (congrFun (doubleLieMatrix_eq_zero_of_isAdSquareZero had
      ⟨Matrix.single (.inr i) (.inl i) (1 : F), Matrix.single_inr_inl_mem_sp i⟩)
      (.inl j)) (.inr j)
    rw [doubleLieMatrix_single_apply] at h0
    simp only [reduceCtorEq, ↓reduceIte, zero_sub, add_zero, Matrix.zero_apply, neg_eq_zero] at h0
    have hsq : c.val (.inl j) (.inr i) * c.val (.inl i) (.inr j) = 0 :=
      (mul_eq_zero.mp h0).resolve_left h2
    rw [hQsym j i] at hsq
    exact mul_self_eq_zero.mp hsq
  -- Step 3: Off-diagonal entries of `P` vanish.
  have hPoff : ∀ i j : l, j ≠ i → c.val (.inl j) (.inl i) = 0 := by
    intro i j hji
    have h0 := congrFun (congrFun (doubleLieMatrix_eq_zero_of_isAdSquareZero had
      ⟨Matrix.single (.inl i) (.inr i) (1 : F), Matrix.single_inl_inr_mem_sp i⟩)
      (.inl j)) (.inr j)
    rw [doubleLieMatrix_single_apply] at h0
    simp only [Sum.inr.injEq, Sum.inl.injEq, hji, ↓reduceIte, zero_sub, add_zero,
      Matrix.zero_apply] at h0
    have hsq0 : 2 * (c.val (.inl j) (.inl i) * c.val (.inl j) (.inl i)) = 0 := by
      calc
        2 * (c.val (.inl j) (.inl i) * c.val (.inl j) (.inl i)) =
            -(2 * (c.val (.inl j) (.inl i) * c.val (.inr i) (.inr j))) := by
          rw [hSneg i j]
          ring
        _ = 0 := by rw [h0]
    have hsq : c.val (.inl j) (.inl i) * c.val (.inl j) (.inl i) = 0 :=
      (mul_eq_zero.mp hsq0).resolve_left h2
    exact mul_self_eq_zero.mp hsq
  -- Step 4: Diagonal entries of `P` vanish, yielding `c = 0`.
  have hPdiag : ∀ i : l, c.val (.inl i) (.inl i) = 0 := by
    intro i
    have h0 := congrFun (congrFun (doubleLieMatrix_eq_zero_of_isAdSquareZero had
      ⟨Matrix.single (.inl i) (.inr i) (1 : F), Matrix.single_inl_inr_mem_sp i⟩)
      (.inl i)) (.inr i)
    rw [doubleLieMatrix_single_apply] at h0
    have hMM1 : (c.val * c.val) (.inl i) (.inl i) =
        c.val (.inl i) (.inl i) * c.val (.inl i) (.inl i) := by
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      have hs1 : ∑ k : l, c.val (.inl i) (.inl k) * c.val (.inl k) (.inl i) =
          c.val (.inl i) (.inl i) * c.val (.inl i) (.inl i) :=
        Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun k _ hki ↦ by
          rw [hPoff i k hki, mul_zero]
      have hs2 : ∑ k : l, c.val (.inl i) (.inr k) * c.val (.inr k) (.inl i) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [hQ i k, zero_mul]
      rw [hs1, hs2, add_zero]
    have hMM2 : (c.val * c.val) (.inr i) (.inr i) =
        c.val (.inl i) (.inl i) * c.val (.inl i) (.inl i) := by
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      have hs1 : ∑ k : l, c.val (.inr i) (.inl k) * c.val (.inl k) (.inr i) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [hR i k, zero_mul]
      have hs2 : ∑ k : l, c.val (.inr i) (.inr k) * c.val (.inr k) (.inr i) =
          c.val (.inl i) (.inl i) * c.val (.inl i) (.inl i) := by
        calc
          ∑ k : l, c.val (.inr i) (.inr k) * c.val (.inr k) (.inr i) =
              c.val (.inr i) (.inr i) * c.val (.inr i) (.inr i) :=
            Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun k _ hki ↦ by
              rw [hSneg k i, hPoff k i hki.symm, neg_zero, mul_zero]
          _ = c.val (.inl i) (.inl i) * c.val (.inl i) (.inl i) := by
            rw [hSneg i i, neg_mul_neg]
      rw [hs1, hs2, zero_add]
    simp only [↓reduceIte, Matrix.zero_apply] at h0
    have h4 : (2 * 2) * (c.val (.inl i) (.inl i) * c.val (.inl i) (.inl i)) = 0 := by
      calc
        (2 * 2) * (c.val (.inl i) (.inl i) * c.val (.inl i) (.inl i)) =
            (c.val * c.val) (.inl i) (.inl i) -
              2 * (c.val (.inl i) (.inl i) * c.val (.inr i) (.inr i)) +
              (c.val * c.val) (.inr i) (.inr i) := by
          rw [hMM1, hMM2, hSneg i i]
          ring
        _ = 0 := h0
    have h22 : (2 * 2 : F) ≠ 0 := mul_ne_zero h2 h2
    exact mul_self_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left h22)
  have hP : ∀ i j : l, c.val (.inl i) (.inl j) = 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      exact hPdiag i
    · exact hPoff j i hij
  apply hc
  apply Subtype.ext
  ext (i | i) (j | j)
  · exact hP i j
  · exact hQ i j
  · exact hR i j
  · simp [hSneg i j, hP j i, Matrix.zero_apply]

/-- Over any field `F` with `(2 : F) ≠ 0`, `sp l F` has no sandwich elements. -/
theorem not_isSandwich_sp {l F : Type*} [DecidableEq l] [Fintype l] [Field F]
    (h2 : (2 : F) ≠ 0) (c : sp l F) :
    ¬ IsSandwich F (sp l F) c :=
  fun h ↦ not_isAdSquareZero_sp h2 h.ne_zero h.isAdSquareZero

end Symplectic

/-! ### 3. Absence of sandwich elements in orthogonal Lie algebras -/

namespace Orthogonal

private lemma diagonal_skew_single_mem {α F : Type*} [DecidableEq α] [Fintype α] [CommRing F]
    (ε : α → F) (r s : α) :
    ε s • Matrix.single r s (1 : F) - ε r • Matrix.single s r (1 : F) ∈
      skewAdjointMatricesLieSubalgebra (Matrix.diagonal ε) := by
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
  ext a b
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul,
    Matrix.single_apply]
  grind

private lemma diagonal_skew_double_entry {α F : Type*} [DecidableEq α] [Fintype α] [Field F]
    {ε : α → F} {c : skewAdjointMatricesLieSubalgebra (Matrix.diagonal ε)}
    (had : IsAdSquareZero F (skewAdjointMatricesLieSubalgebra (Matrix.diagonal ε)) c)
    (r s u v : α) :
    ε s * ((if v = s then (c.val * c.val) u r else 0) - 2 * (c.val u r * c.val s v) +
        (if u = r then (c.val * c.val) s v else 0)) -
      ε r * ((if v = r then (c.val * c.val) u s else 0) - 2 * (c.val u s * c.val r v) +
        (if u = s then (c.val * c.val) r v else 0)) = 0 := by
  have h0 := doubleLieMatrix_eq_zero_of_isAdSquareZero had
    ⟨ε s • Matrix.single r s (1 : F) - ε r • Matrix.single s r (1 : F),
      diagonal_skew_single_mem ε r s⟩
  rw [doubleLieMatrix_sub, doubleLieMatrix_smul, doubleLieMatrix_smul] at h0
  have hent := congrFun (congrFun h0 u) v
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
    doubleLieMatrix_single_apply] at hent
  exact hent

private lemma diagonal_skew_rel {α F : Type*} [DecidableEq α] [Fintype α] [Field F]
    {ε : α → F} (c : skewAdjointMatricesLieSubalgebra (Matrix.diagonal ε)) (a b : α) :
    c.val b a * ε b = -(ε a * c.val a b) := by
  have hprop := c.property
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair] at hprop
  have hent := congrFun (congrFun hprop a) b
  simpa [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply,
    Matrix.neg_apply, mul_neg] using hent

private lemma diagonal_skew_diag_zero {α F : Type*} [DecidableEq α] [Fintype α] [Field F]
    (h2 : (2 : F) ≠ 0) {ε : α → F} (hε : ∀ k, ε k ≠ 0)
    (c : skewAdjointMatricesLieSubalgebra (Matrix.diagonal ε)) (a : α) :
    c.val a a = 0 := by
  have h := diagonal_skew_rel c a a
  have hmul : 2 * (ε a * c.val a a) = 0 := by
    calc
      2 * (ε a * c.val a a) = c.val a a * ε a + ε a * c.val a a := by ring
      _ = -(ε a * c.val a a) + ε a * c.val a a := by rw [h]
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h2)).resolve_left (hε a)

private lemma diagonal_skew_four_distinct_mul_eq_zero {α F : Type*} [DecidableEq α] [Fintype α]
    [Field F] (h2 : (2 : F) ≠ 0) {ε : α → F} (hε : ∀ k, ε k ≠ 0)
    {c : skewAdjointMatricesLieSubalgebra (Matrix.diagonal ε)}
    (had : IsAdSquareZero F (skewAdjointMatricesLieSubalgebra (Matrix.diagonal ε)) c)
    {a b c' d : α} (hab : a ≠ b) (hac : a ≠ c') (had' : a ≠ d)
    (hbc : b ≠ c') (hbd : b ≠ d) (hcd : c' ≠ d) :
    c.val a b * c.val c' d = 0 := by
  have hdisj : ∀ {u r s v : α}, u ≠ r → u ≠ s → v ≠ r → v ≠ s →
      ε s * (c.val u r * c.val s v) = ε r * (c.val u s * c.val r v) := by
    intro u r s v hur hus hvr hvs
    have hent := diagonal_skew_double_entry had r s u v
    simp only [hvs, hvr, hur, hus, ↓reduceIte, zero_sub, add_zero] at hent
    have h2term : 2 * (ε s * (c.val u r * c.val s v) - ε r * (c.val u s * c.val r v)) = 0 := by
      calc
        2 * (ε s * (c.val u r * c.val s v) - ε r * (c.val u s * c.val r v)) =
            -(ε s * -(2 * (c.val u r * c.val s v)) - ε r * -(2 * (c.val u s * c.val r v))) := by
          ring
        _ = 0 := by rw [hent, neg_zero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2term).resolve_left h2)
  have h1 : ε c' * (c.val a b * c.val c' d) = ε b * (c.val a c' * c.val b d) :=
    hdisj hab hac hbd.symm hcd.symm
  have h2_raw : ε d * (c.val a b * c.val d c') = ε b * (c.val a d * c.val b c') :=
    hdisj hab had' hbc.symm hcd
  have h2' : -(ε c' * (c.val a b * c.val c' d)) = ε b * (c.val a d * c.val b c') := by
    have hdc : c.val d c' * ε d = -(ε c' * c.val c' d) := diagonal_skew_rel c c' d
    calc
      -(ε c' * (c.val a b * c.val c' d)) = c.val a b * (-(ε c' * c.val c' d)) := by ring
      _ = c.val a b * (c.val d c' * ε d) := by rw [hdc]
      _ = ε d * (c.val a b * c.val d c') := by ring
      _ = ε b * (c.val a d * c.val b c') := h2_raw
  have h3_raw : ε d * (c.val a c' * c.val d b) = ε c' * (c.val a d * c.val c' b) :=
    hdisj hac had' hbc hbd
  have h3' : c.val a c' * c.val b d = c.val a d * c.val b c' := by
    have hdb : c.val d b * ε d = -(ε b * c.val b d) := diagonal_skew_rel c b d
    have hcb : c.val c' b * ε c' = -(ε b * c.val b c') := diagonal_skew_rel c b c'
    have h3eq : -(ε b * (c.val a c' * c.val b d)) = -(ε b * (c.val a d * c.val b c')) := by
      calc
        -(ε b * (c.val a c' * c.val b d)) = c.val a c' * (-(ε b * c.val b d)) := by ring
        _ = c.val a c' * (c.val d b * ε d) := by rw [hdb]
        _ = ε d * (c.val a c' * c.val d b) := by ring
        _ = ε c' * (c.val a d * c.val c' b) := h3_raw
        _ = c.val a d * (c.val c' b * ε c') := by ring
        _ = c.val a d * (-(ε b * c.val b c')) := by rw [hcb]
        _ = -(ε b * (c.val a d * c.val b c')) := by ring
    exact mul_left_cancel₀ (hε b) (neg_inj.mp h3eq)
  have hsum : 2 * (ε b * (c.val a c' * c.val b d)) = 0 := by
    calc
      2 * (ε b * (c.val a c' * c.val b d)) =
          ε b * (c.val a c' * c.val b d) + ε b * (c.val a d * c.val b c') := by
        rw [h3']; ring
      _ = ε c' * (c.val a b * c.val c' d) + -(ε c' * (c.val a b * c.val c' d)) := by
        rw [← h1, ← h2']
      _ = 0 := add_neg_cancel _
  have hzero : c.val a c' * c.val b d = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_left h2)).resolve_left (hε b)
  rw [hzero, mul_zero] at h1
  exact (mul_eq_zero.mp h1).resolve_left (hε c')

private lemma diagonal_skew_three_distinct_mul_eq_zero {α F : Type*} [DecidableEq α] [Fintype α]
    [Field F] (h2 : (2 : F) ≠ 0) {ε : α → F} (hε : ∀ k, ε k ≠ 0)
    {c : skewAdjointMatricesLieSubalgebra (Matrix.diagonal ε)}
    (had : IsAdSquareZero F (skewAdjointMatricesLieSubalgebra (Matrix.diagonal ε)) c)
    {r s t : α} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    c.val r s * c.val r t = 0 := by
  have hent := diagonal_skew_double_entry had r s r t
  have hrr := diagonal_skew_diag_zero h2 hε c r
  simp only [hst.symm, hrt.symm, hrs, hrr, zero_mul, mul_zero, sub_zero, zero_sub, ↓reduceIte,
    add_zero] at hent
  have hprod : c.val r s * (ε s * (c.val * c.val) s t + 2 * (ε r * (c.val r s * c.val r t))) =
      0 := by
    calc
      c.val r s * (ε s * (c.val * c.val) s t + 2 * (ε r * (c.val r s * c.val r t))) =
          c.val r s *
            (ε s * (0 + (c.val * c.val) s t) - ε r * -(2 * (c.val r s * c.val r t))) := by
        ring
      _ = 0 := by rw [hent, mul_zero]
  have hsum : c.val r s * (c.val * c.val) s t = c.val r s * (c.val s r * c.val r t) := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_eq_single_of_mem r (Finset.mem_univ r) fun k _ hkr ↦ by
      by_cases hks : k = s
      · rw [hks, diagonal_skew_diag_zero h2 hε c s, zero_mul, mul_zero]
      · by_cases hkt : k = t
        · rw [hkt, diagonal_skew_diag_zero h2 hε c t, mul_zero, mul_zero]
        · have h4 := diagonal_skew_four_distinct_mul_eq_zero h2 hε had hrs hkr.symm hrt
            (Ne.symm hks) hst hkt
          calc
            c.val r s * (c.val s k * c.val k t) = c.val s k * (c.val r s * c.val k t) := by ring
            _ = 0 := by rw [h4, mul_zero]
  have hsr : c.val s r * ε s = -(ε r * c.val r s) := diagonal_skew_rel c r s
  have hsq : ε r * (c.val r s * (c.val r s * c.val r t)) = 0 := by
    calc
      ε r * (c.val r s * (c.val r s * c.val r t)) =
          (-(ε r * c.val r s)) * (c.val r s * c.val r t) +
            2 * (ε r * (c.val r s * (c.val r s * c.val r t))) := by ring
      _ = (c.val s r * ε s) * (c.val r s * c.val r t) +
            2 * (ε r * (c.val r s * (c.val r s * c.val r t))) := by rw [hsr]
      _ = ε s * (c.val r s * (c.val s r * c.val r t)) +
            c.val r s * (2 * (ε r * (c.val r s * c.val r t))) := by ring
      _ = c.val r s * (ε s * (c.val * c.val) s t + 2 * (ε r * (c.val r s * c.val r t))) := by
        rw [← hsum]; ring
      _ = 0 := hprod
  have hmul : c.val r s * (c.val r s * c.val r t) = 0 := (mul_eq_zero.mp hsq).resolve_left (hε r)
  by_cases h0 : c.val r s = 0
  · rw [h0, zero_mul]
  · exact (mul_eq_zero.mp hmul).resolve_left h0

private lemma eq_zero_of_isAdSquareZero_skewAdjoint_diagonal {α F : Type*}
    [DecidableEq α] [Fintype α] [Field F] (h2 : (2 : F) ≠ 0) (hcard : Fintype.card α ≠ 2)
    {ε : α → F} (hε : ∀ k, ε k ≠ 0)
    {c : skewAdjointMatricesLieSubalgebra (Matrix.diagonal ε)}
    (had : IsAdSquareZero F (skewAdjointMatricesLieSubalgebra (Matrix.diagonal ε)) c) :
    c = 0 := by
  -- Step 1: Handle `Fintype.card α ≤ 1` directly from skew-adjointness.
  by_cases hle : Fintype.card α ≤ 1
  · have hsub : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp hle
    apply Subtype.ext
    ext a b
    rw [ZeroMemClass.coe_zero, Matrix.zero_apply, Subsingleton.elim b a,
      diagonal_skew_diag_zero h2 hε c a]
  -- Step 2: For `Fintype.card α ≥ 3`, assume `c.val r s ≠ 0` and pick a third index `t`.
  have hge : 3 ≤ Fintype.card α := by omega
  apply Subtype.ext
  ext r s
  by_cases hrs : r = s
  · subst hrs
    exact diagonal_skew_diag_zero h2 hε c r
  by_contra hne
  have hsr_ne : c.val s r ≠ 0 := by
    intro hsr0
    have hrel := diagonal_skew_rel c r s
    rw [hsr0, zero_mul, eq_comm, neg_eq_zero] at hrel
    exact hne ((mul_eq_zero.mp hrel).resolve_left (hε r))
  have hthird_nonempty : ((Finset.univ.erase r).erase s).Nonempty := by
    rw [← Finset.card_pos]
    have h1 : (Finset.univ.erase r).card = Fintype.card α - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
    have h2c : ((Finset.univ.erase r).erase s).card = (Finset.univ.erase r).card - 1 :=
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hrs, Finset.mem_univ s⟩)
    omega
  obtain ⟨t, ht_mem⟩ := hthird_nonempty
  have hts : t ≠ s := (Finset.mem_erase.mp ht_mem).1
  have htr : t ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp ht_mem).2).1
  -- Step 3: Vanish entries outside `{r, s}` and evaluate the double bracket at `(r, t)`.
  have hrk : ∀ k : α, k ≠ r → k ≠ s → c.val r k = 0 := fun k hkr hks ↦
    (mul_eq_zero.mp
      (diagonal_skew_three_distinct_mul_eq_zero h2 hε had hrs hkr.symm hks.symm)).resolve_left hne
  have hkr : ∀ k : α, k ≠ r → k ≠ s → c.val k r = 0 := fun k hkr' hks ↦ by
    have hrel := diagonal_skew_rel c r k
    rw [hrk k hkr' hks, mul_zero, neg_zero] at hrel
    exact (mul_eq_zero.mp hrel).resolve_right (hε k)
  have hsk : ∀ k : α, k ≠ r → k ≠ s → c.val s k = 0 := fun k hkr' hks ↦
    (mul_eq_zero.mp (diagonal_skew_three_distinct_mul_eq_zero h2 hε had (Ne.symm hrs) hks.symm
      hkr'.symm)).resolve_left hsr_ne
  have hks : ∀ k : α, k ≠ r → k ≠ s → c.val k s = 0 := fun k hkr' hks' ↦ by
    have hrel := diagonal_skew_rel c s k
    rw [hsk k hkr' hks', mul_zero, neg_zero] at hrel
    exact (mul_eq_zero.mp hrel).resolve_right (hε k)
  have hkm : ∀ k m : α, k ≠ r → k ≠ s → m ≠ r → m ≠ s → c.val k m = 0 := by
    intro k m hkr' hks' hmr hms
    by_cases hkm_eq : k = m
    · subst hkm_eq
      exact diagonal_skew_diag_zero h2 hε c k
    · exact (mul_eq_zero.mp (diagonal_skew_four_distinct_mul_eq_zero h2 hε had hrs hkr'.symm
        hmr.symm hks'.symm hms.symm hkm_eq)).resolve_left hne
  have hMM_tt : (c.val * c.val) t t = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hkr' : k = r
    · rw [hkr', hkr t htr hts, zero_mul]
    · by_cases hks' : k = s
      · rw [hks', hks t htr hts, zero_mul]
      · rw [hkm t k htr hts hkr' hks', zero_mul]
  have hMM_rr : (c.val * c.val) r r = c.val r s * c.val s r := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_single_of_mem s (Finset.mem_univ s) fun k _ hks' ↦ by
      by_cases hkr' : k = r
      · rw [hkr', diagonal_skew_diag_zero h2 hε c r, zero_mul]
      · rw [hrk k hkr' hks', zero_mul]
  have hent := diagonal_skew_double_entry had r t r t
  have hrr := diagonal_skew_diag_zero h2 hε c r
  have htt := diagonal_skew_diag_zero h2 hε c t
  have hrt := hrk t htr hts
  simp only [htr, htr.symm, hrr, htt, hrt, mul_zero, sub_zero, ↓reduceIte, hMM_rr, hMM_tt,
    add_zero] at hent
  have hprod0 : c.val r s * c.val s r = 0 := (mul_eq_zero.mp hent).resolve_left (hε t)
  rcases mul_eq_zero.mp hprod0 with h0 | h0
  · exact hne h0
  · exact hsr_ne h0

/-- Over any field `F` with `(2 : F) ≠ 0`, a finite index type `α` with `Fintype.card α ≠ 2`, and
a nowhere-vanishing diagonal form `ε : α → F`,
`skewAdjointMatricesLieSubalgebra (Matrix.diagonal ε)` has no nonzero square-zero adjoint
elements. -/
theorem not_isAdSquareZero_skewAdjoint_diagonal {α F : Type*} [DecidableEq α] [Fintype α] [Field F]
    (h2 : (2 : F) ≠ 0) (hcard : Fintype.card α ≠ 2) {ε : α → F} (hε : ∀ k, ε k ≠ 0)
    {c : skewAdjointMatricesLieSubalgebra (Matrix.diagonal ε)} (hc : c ≠ 0) :
    ¬ IsAdSquareZero F (skewAdjointMatricesLieSubalgebra (Matrix.diagonal ε)) c :=
  fun had ↦ hc (eq_zero_of_isAdSquareZero_skewAdjoint_diagonal h2 hcard hε had)

/-- Over any field `F` with `(2 : F) ≠ 0`, a finite index type `α` with `Fintype.card α ≠ 2`, and
a nowhere-vanishing diagonal form `ε : α → F`,
`skewAdjointMatricesLieSubalgebra (Matrix.diagonal ε)` has no sandwich elements. -/
theorem not_isSandwich_skewAdjoint_diagonal {α F : Type*} [DecidableEq α] [Fintype α] [Field F]
    (h2 : (2 : F) ≠ 0) (hcard : Fintype.card α ≠ 2) {ε : α → F} (hε : ∀ k, ε k ≠ 0)
    (c : skewAdjointMatricesLieSubalgebra (Matrix.diagonal ε)) :
    ¬ IsSandwich F (skewAdjointMatricesLieSubalgebra (Matrix.diagonal ε)) c :=
  fun h ↦ not_isAdSquareZero_skewAdjoint_diagonal h2 hcard hε h.ne_zero h.isAdSquareZero

/-- Over any field `F` with `(2 : F) ≠ 0` and `Fintype.card p + Fintype.card q ≠ 2`, `so' p q F`
has no nonzero square-zero adjoint elements. -/
theorem not_isAdSquareZero_so' {p q F : Type*} [DecidableEq p] [DecidableEq q]
    [Fintype p] [Fintype q] [Field F] (h2 : (2 : F) ≠ 0)
    (hpq : Fintype.card p + Fintype.card q ≠ 2) {c : so' p q F} (hc : c ≠ 0) :
    ¬ IsAdSquareZero F (so' p q F) c := by
  have hcard : Fintype.card (p ⊕ q) ≠ 2 := by simpa [Fintype.card_sum] using hpq
  have hε : ∀ k : p ⊕ q, Sum.elim (fun _ : p ↦ (1 : F)) (fun _ : q ↦ (-1 : F)) k ≠ 0 := by
    intro k
    cases k <;> simp
  exact not_isAdSquareZero_skewAdjoint_diagonal h2 hcard hε hc

/-- Over any field `F` with `(2 : F) ≠ 0` and `Fintype.card p + Fintype.card q ≠ 2`, `so' p q F`
has no sandwich elements. -/
theorem not_isSandwich_so' {p q F : Type*} [DecidableEq p] [DecidableEq q]
    [Fintype p] [Fintype q] [Field F] (h2 : (2 : F) ≠ 0)
    (hpq : Fintype.card p + Fintype.card q ≠ 2) (c : so' p q F) :
    ¬ IsSandwich F (so' p q F) c :=
  fun h ↦ not_isAdSquareZero_so' h2 hpq h.ne_zero h.isAdSquareZero

/-- Over any field `F` with `(2 : F) ≠ 0` and `Fintype.card n ≠ 2`, `so n F` has no nonzero
square-zero adjoint elements. -/
theorem not_isAdSquareZero_so {n F : Type*} [DecidableEq n] [Fintype n] [Field F]
    (h2 : (2 : F) ≠ 0) (hn : Fintype.card n ≠ 2) {c : so n F} (hc : c ≠ 0) :
    ¬ IsAdSquareZero F (so n F) c := by
  intro had
  let e : so n F ≃ₗ⁅F⁆ skewAdjointMatricesLieSubalgebra (Matrix.diagonal (fun _ : n ↦ (1 : F))) :=
    LieEquiv.ofEq _ _ (by ext A; rw [so, Matrix.diagonal_one])
  have hec : e c ≠ 0 := fun h0 ↦ hc (e.injective (h0.trans (map_zero e).symm))
  have had' : IsAdSquareZero F
      (skewAdjointMatricesLieSubalgebra (Matrix.diagonal (fun _ : n ↦ (1 : F)))) (e c) :=
    (LieEquiv.isAdSquareZero_iff e c).mpr had
  exact not_isAdSquareZero_skewAdjoint_diagonal h2 hn (fun _ ↦ one_ne_zero) hec had'

/-- Over any field `F` with `(2 : F) ≠ 0` and `Fintype.card n ≠ 2`, `so n F` has no sandwich
elements. -/
theorem not_isSandwich_so {n F : Type*} [DecidableEq n] [Fintype n] [Field F]
    (h2 : (2 : F) ≠ 0) (hn : Fintype.card n ≠ 2) (c : so n F) :
    ¬ IsSandwich F (so n F) c :=
  fun h ↦ not_isAdSquareZero_so h2 hn h.ne_zero h.isAdSquareZero

/-- Over any field `F` with `(2 : F) ≠ 0` and `Fintype.card l ≠ 1`, `typeD l F` has no nonzero
square-zero adjoint elements. -/
theorem not_isAdSquareZero_typeD {l F : Type*} [DecidableEq l] [Fintype l] [Field F]
    (h2 : (2 : F) ≠ 0) (hl : Fintype.card l ≠ 1) {c : typeD l F} (hc : c ≠ 0) :
    ¬ IsAdSquareZero F (typeD l F) c := by
  intro had
  have hinv : Invertible (2 : F) := invertibleOfNonzero h2
  let e := typeDEquivSo' l F
  have hec : e c ≠ 0 := fun h0 ↦ hc (e.injective (h0.trans (map_zero e).symm))
  have hll : Fintype.card l + Fintype.card l ≠ 2 := by omega
  exact not_isAdSquareZero_so' h2 hll hec ((LieEquiv.isAdSquareZero_iff e c).mpr had)

/-- Over any field `F` with `(2 : F) ≠ 0` and `Fintype.card l ≠ 1`, `typeD l F` has no sandwich
elements. -/
theorem not_isSandwich_typeD {l F : Type*} [DecidableEq l] [Fintype l] [Field F]
    (h2 : (2 : F) ≠ 0) (hl : Fintype.card l ≠ 1) (c : typeD l F) :
    ¬ IsSandwich F (typeD l F) c :=
  fun h ↦ not_isAdSquareZero_typeD h2 hl h.ne_zero h.isAdSquareZero

/-- Over any field `F` with `(2 : F) ≠ 0`, `typeB l F` has no nonzero square-zero adjoint
elements. -/
theorem not_isAdSquareZero_typeB {l F : Type*} [DecidableEq l] [Fintype l] [Field F]
    (h2 : (2 : F) ≠ 0) {c : typeB l F} (hc : c ≠ 0) :
    ¬ IsAdSquareZero F (typeB l F) c := by
  intro had
  have hinv : Invertible (2 : F) := invertibleOfNonzero h2
  let e := typeBEquivSo' l F
  have hec : e c ≠ 0 := fun h0 ↦ hc (e.injective (h0.trans (map_zero e).symm))
  have hcard : Fintype.card (Unit ⊕ l) + Fintype.card l ≠ 2 := by
    rw [Fintype.card_sum, Fintype.card_unique]
    omega
  exact not_isAdSquareZero_so' h2 hcard hec ((LieEquiv.isAdSquareZero_iff e c).mpr had)

/-- Over any field `F` with `(2 : F) ≠ 0`, `typeB l F` has no sandwich elements. -/
theorem not_isSandwich_typeB {l F : Type*} [DecidableEq l] [Fintype l] [Field F]
    (h2 : (2 : F) ≠ 0) (c : typeB l F) :
    ¬ IsSandwich F (typeB l F) c :=
  fun h ↦ not_isAdSquareZero_typeB h2 h.ne_zero h.isAdSquareZero

end Orthogonal

/-! ### 4. Hypothesis-sharpness theorems and private non-vacuity witnesses -/

namespace Symplectic

/-- When `Fintype.card l = 1` and `(2 : R) = 0` in a nontrivial commutative ring `R`, `sp l R`
contains a nonzero sandwich element, showing that `(2 : F) ≠ 0` is sharp in
`PaperLib.LieAlgebra.Symplectic.not_isSandwich_sp`. -/
theorem exists_isSandwich_sp_of_two_eq_zero {l R : Type*} [DecidableEq l] [Fintype l]
    [CommRing R] [Nontrivial R] (hl : Fintype.card l = 1) (h2 : (2 : R) = 0) :
    ∃ c : sp l R, c ≠ 0 ∧ IsSandwich R (sp l R) c := by
  have hsub : Subsingleton l := Fintype.card_le_one_iff_subsingleton.mp hl.le
  obtain ⟨i₀⟩ : Nonempty l := Fintype.card_pos_iff.mp (by omega)
  let c : sp l R :=
    ⟨Matrix.single (.inl i₀) (.inr i₀) (1 : R), Matrix.single_inl_inr_mem_sp i₀⟩
  have hneg : ∀ a : R, -a = a := fun a ↦
    neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul, h2, zero_mul])
  have hmul : ∀ x : sp l R,
      ⁅x, c⁆.val = x.val (.inr i₀) (.inl i₀) • (1 : Matrix (l ⊕ l) (l ⊕ l) R) := by
    intro x
    obtain ⟨_, _, hSneg⟩ := (Matrix.mem_symplecticLieAlgebra_iff x.val).mp x.property
    have hdiag := hSneg i₀ i₀
    rw [hneg] at hdiag
    rw [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket]
    ext (i | i) (j | j)
    · have hi := Subsingleton.elim i i₀
      have hj := Subsingleton.elim j i₀
      subst hi hj
      simp [c, Matrix.mul_apply, Matrix.single_apply, hneg]
    · have hi := Subsingleton.elim i i₀
      have hj := Subsingleton.elim j i₀
      subst hi hj
      simp [c, Matrix.mul_apply, Matrix.single_apply, hdiag]
    · have hi := Subsingleton.elim i i₀
      have hj := Subsingleton.elim j i₀
      subst hi hj
      simp [c, Matrix.mul_apply]
    · have hi := Subsingleton.elim i i₀
      have hj := Subsingleton.elim j i₀
      subst hi hj
      simp [c, Matrix.mul_apply, Matrix.single_apply]
  have hbracket_c : ∀ x y : sp l R, ⁅⁅x, c⁆, y⁆ = 0 := fun x y ↦ by
    apply Subtype.ext
    rw [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, hmul x,
      ZeroMemClass.coe_zero, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      sub_self]
  have hc_ne : c ≠ 0 := by
    intro h0
    have hent := congrFun (congrFun (congrArg Subtype.val h0) (.inl i₀)) (.inr i₀)
    simp [c] at hent
  refine ⟨c, hc_ne, isSandwich_iff_forall_lie.mpr
    ⟨hc_ne, fun x ↦ hbracket_c x c, fun u z ↦ by rw [hbracket_c u z, zero_lie]⟩⟩

/-- When `Fintype.card l = 1` and `(2 : R) = 0` in a nontrivial commutative ring `R`, `sp l R`
contains a nonzero square-zero adjoint element, showing that `(2 : F) ≠ 0` is sharp in
`PaperLib.LieAlgebra.Symplectic.not_isAdSquareZero_sp`. -/
theorem exists_isAdSquareZero_sp_of_two_eq_zero {l R : Type*} [DecidableEq l] [Fintype l]
    [CommRing R] [Nontrivial R] (hl : Fintype.card l = 1) (h2 : (2 : R) = 0) :
    ∃ c : sp l R, c ≠ 0 ∧ IsAdSquareZero R (sp l R) c := by
  obtain ⟨c, hc, hsand⟩ := exists_isSandwich_sp_of_two_eq_zero hl h2
  exact ⟨c, hc, hsand.isAdSquareZero⟩

private theorem not_isAdSquareZero_sp_fin_two_rat {c : sp (Fin 2) ℚ} (hc : c ≠ 0) :
    ¬ IsAdSquareZero ℚ (sp (Fin 2) ℚ) c :=
  not_isAdSquareZero_sp (by norm_num) hc

private theorem not_isSandwich_sp_fin_two_rat (c : sp (Fin 2) ℚ) :
    ¬ IsSandwich ℚ (sp (Fin 2) ℚ) c :=
  not_isSandwich_sp (by norm_num) c

private theorem exists_isSandwich_sp_fin_one_zmod_two :
    ∃ c : sp (Fin 1) (ZMod 2), c ≠ 0 ∧ IsSandwich (ZMod 2) (sp (Fin 1) (ZMod 2)) c :=
  exists_isSandwich_sp_of_two_eq_zero (Fintype.card_fin 1) (ZMod.natCast_self 2)

private theorem exists_isAdSquareZero_sp_fin_one_zmod_two :
    ∃ c : sp (Fin 1) (ZMod 2), c ≠ 0 ∧ IsAdSquareZero (ZMod 2) (sp (Fin 1) (ZMod 2)) c :=
  exists_isAdSquareZero_sp_of_two_eq_zero (Fintype.card_fin 1) (ZMod.natCast_self 2)

end Symplectic

namespace Orthogonal

private def soTwoGen {n F : Type*} [DecidableEq n] [Fintype n] [CommRing F]
    (i₀ i₁ : n) : so n F :=
  ⟨Matrix.single i₀ i₁ (1 : F) - Matrix.single i₁ i₀ (1 : F), by
    rw [mem_so]
    ext a b
    simp only [Matrix.transpose_sub, Matrix.transpose_single, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.single_apply]
    grind⟩

private lemma eq_smul_soTwoGen {n F : Type*} [DecidableEq n] [Fintype n] [Field F]
    (h2 : (2 : F) ≠ 0) {i₀ i₁ : n} (hne : i₀ ≠ i₁) (hcov : ∀ k : n, k = i₀ ∨ k = i₁)
    (x : so n F) :
    x = x.val i₀ i₁ • soTwoGen i₀ i₁ := by
  have hx := (mem_so n F x.val).mp x.property
  have hdiag : ∀ a : n, x.val a a = 0 := fun a ↦ by
    have ha := congrFun (congrFun hx a) a
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at ha
    have hmul : (2 : F) * x.val a a = 0 := by
      calc
        (2 : F) * x.val a a = x.val a a + x.val a a := two_mul _
        _ = -x.val a a + x.val a a := by nth_rw 1 [ha]
        _ = 0 := neg_add_cancel _
    exact (mul_eq_zero.mp hmul).resolve_left h2
  have hskew : x.val i₁ i₀ = -x.val i₀ i₁ := by
    have h := congrFun (congrFun hx i₀) i₁
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
  apply Subtype.ext
  ext a b
  rcases hcov a with ha | ha <;> rcases hcov b with hb | hb <;> rw [ha, hb]
  · simp [soTwoGen, hdiag i₀, hne.symm]
  · simp [soTwoGen, hne, hne.symm]
  · simp [soTwoGen, hskew, hne, hne.symm]
  · simp [soTwoGen, hdiag i₁, hne]

/-- When `(2 : F) ≠ 0` and `Fintype.card n = 2`, the orthogonal Lie algebra `so n F` is
abelian. -/
theorem isLieAbelian_so_of_card_eq_two {n F : Type*} [DecidableEq n] [Fintype n] [Field F]
    (h2 : (2 : F) ≠ 0) (hn : Fintype.card n = 2) : IsLieAbelian (so n F) := by
  let e := Fintype.equivFinOfCardEq hn
  let i₀ := e.symm 0
  let i₁ := e.symm 1
  have hne : i₀ ≠ i₁ := fun h ↦ by
    have := congrArg e h
    simp [i₀, i₁] at this
  have hcov : ∀ k : n, k = i₀ ∨ k = i₁ := fun k ↦ by
    have hk : e k = 0 ∨ e k = 1 := by omega
    rcases hk with h0 | h1
    · exact Or.inl (by simp [i₀, ← h0])
    · exact Or.inr (by simp [i₁, ← h1])
  refine ⟨fun x y ↦ ?_⟩
  rw [eq_smul_soTwoGen h2 hne hcov x, eq_smul_soTwoGen h2 hne hcov y, smul_lie, lie_smul,
    lie_self, smul_zero, smul_zero]

/-- Over any nontrivial commutative ring `R`, when `Fintype.card n = 2`, `so n R` is
nontrivial. -/
theorem nontrivial_so_of_card_eq_two {n R : Type*} [DecidableEq n] [Fintype n] [CommRing R]
    [Nontrivial R] (hn : Fintype.card n = 2) : Nontrivial (so n R) := by
  let e := Fintype.equivFinOfCardEq hn
  let i₀ := e.symm 0
  let i₁ := e.symm 1
  have hne : i₀ ≠ i₁ := fun h ↦ by
    have := congrArg e h
    simp [i₀, i₁] at this
  refine ⟨⟨soTwoGen i₀ i₁, 0, fun h0 ↦ ?_⟩⟩
  have h := congrFun (congrFun (congrArg Subtype.val h0) i₀) i₁
  simp [soTwoGen, hne, hne.symm] at h

/-- When `(2 : F) ≠ 0` and `Fintype.card n = 2`, `so n F` contains a nonzero sandwich element,
showing that `Fintype.card n ≠ 2` is sharp in `PaperLib.LieAlgebra.Orthogonal.not_isSandwich_so`. -/
theorem exists_isSandwich_so_of_card_eq_two {n F : Type*} [DecidableEq n] [Fintype n] [Field F]
    (h2 : (2 : F) ≠ 0) (hn : Fintype.card n = 2) :
    ∃ c : so n F, c ≠ 0 ∧ IsSandwich F (so n F) c := by
  have habel := isLieAbelian_so_of_card_eq_two h2 hn
  have hnontriv := nontrivial_so_of_card_eq_two (R := F) hn
  obtain ⟨c, hc⟩ := exists_ne (0 : so n F)
  refine ⟨c, hc, isSandwich_iff_forall_lie.mpr ⟨hc, fun x ↦ ?_, fun u z ↦ ?_⟩⟩
  · simp [habel.trivial]
  · simp [habel.trivial]

private theorem not_isAdSquareZero_so_fin_three_rat {c : so (Fin 3) ℚ} (hc : c ≠ 0) :
    ¬ IsAdSquareZero ℚ (so (Fin 3) ℚ) c :=
  not_isAdSquareZero_so (by norm_num) (by decide) hc

private theorem not_isSandwich_so_fin_three_rat (c : so (Fin 3) ℚ) :
    ¬ IsSandwich ℚ (so (Fin 3) ℚ) c :=
  not_isSandwich_so (by norm_num) (by decide) c

private theorem not_isAdSquareZero_typeB_fin_two_rat {c : typeB (Fin 2) ℚ} (hc : c ≠ 0) :
    ¬ IsAdSquareZero ℚ (typeB (Fin 2) ℚ) c :=
  not_isAdSquareZero_typeB (by norm_num) hc

private theorem not_isSandwich_typeB_fin_two_rat (c : typeB (Fin 2) ℚ) :
    ¬ IsSandwich ℚ (typeB (Fin 2) ℚ) c :=
  not_isSandwich_typeB (by norm_num) c

private theorem not_isAdSquareZero_typeD_fin_three_rat {c : typeD (Fin 3) ℚ} (hc : c ≠ 0) :
    ¬ IsAdSquareZero ℚ (typeD (Fin 3) ℚ) c :=
  not_isAdSquareZero_typeD (by norm_num) (by decide) hc

private theorem not_isSandwich_typeD_fin_three_rat (c : typeD (Fin 3) ℚ) :
    ¬ IsSandwich ℚ (typeD (Fin 3) ℚ) c :=
  not_isSandwich_typeD (by norm_num) (by decide) c

private theorem isLieAbelian_so_fin_two_rat : IsLieAbelian (so (Fin 2) ℚ) :=
  isLieAbelian_so_of_card_eq_two (by norm_num) (Fintype.card_fin 2)

private theorem nontrivial_so_fin_two_rat : Nontrivial (so (Fin 2) ℚ) :=
  nontrivial_so_of_card_eq_two (Fintype.card_fin 2)

private theorem exists_isSandwich_so_fin_two_rat :
    ∃ c : so (Fin 2) ℚ, c ≠ 0 ∧ IsSandwich ℚ (so (Fin 2) ℚ) c :=
  exists_isSandwich_so_of_card_eq_two (by norm_num) (Fintype.card_fin 2)

end Orthogonal

end PaperLib.LieAlgebra
