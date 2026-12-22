module

public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg
public import Mathlib.LinearAlgebra.Matrix.Transvection

import PaperLib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Totally Nonnegative Matrices: Cauchy–Binet Closure, Transvections, and Diagonal Positivity

This module extends `Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg`
(`Matrix.IsTotallyNonneg`) with reusable infrastructure over ordered commutative rings and
integral domains:
1. **Cauchy–Binet closure**: products (`PaperLib.Matrix.IsTotallyNonneg.mul_of_ordered`) and powers
   (`PaperLib.Matrix.IsTotallyNonneg.pow`) of totally nonnegative matrices remain totally
   nonnegative, using `Matrix.det_mul_eq_sum_orderEmb` from
   `PaperLib.LinearAlgebra.Matrix.Adjugate`; plus full determinant nonnegativity
   (`PaperLib.Matrix.IsTotallyNonneg.det_nonneg`), `Finset`-indexed minor nonnegativity
   (`PaperLib.Matrix.IsTotallyNonneg.det_submatrix_finset_nonneg`), and the explicit `2 × 2`
   characterization (`PaperLib.Matrix.isTotallyNonneg_fin_two_iff`).
2. **Adjacent elementary bidiagonal matrices**: `transvection i j c` is totally nonnegative for
   `0 ≤ c` whenever `i` and `j` are adjacent (`(i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i`), proved by
   showing every non-identity permutation contributes zero to any submatrix determinant
   (`PaperLib.Matrix.isTotallyNonneg_transvection_of_succ_eq`), together with a `3 × 3` sharpness
   witness showing non-adjacent transvections (`E(0, 2)`) fail total nonnegativity.
3. **Zero-row propagation and diagonal positivity**: row-zero propagation
   (`PaperLib.Matrix.IsTotallyNonneg.eq_zero_row_of_le_col_zero`), non-vanishing of preceding-row
   entries under invertibility (`PaperLib.Matrix.IsTotallyNonneg.ne_zero_of_row_succ_ne_zero`), and
   the theorem that every diagonal entry of an invertible totally nonnegative matrix over a strictly
   ordered integral domain is strictly positive
   (`PaperLib.Matrix.IsTotallyNonneg.det_eq_zero_of_diag_eq_zero`,
   `PaperLib.Matrix.IsTotallyNonneg.diag_pos_of_det_ne_zero`,
   `PaperLib.Matrix.IsTotallyNonneg.diag_pos_of_isUnit`).

## Main results

* `PaperLib.Matrix.IsTotallyNonneg.mul_of_ordered`, `PaperLib.Matrix.IsTotallyNonneg.pow`,
  `PaperLib.Matrix.IsTotallyNonneg.det_nonneg`,
  `PaperLib.Matrix.IsTotallyNonneg.det_submatrix_finset_nonneg`,
  `PaperLib.Matrix.isTotallyNonneg_fin_two_iff`
* `PaperLib.Matrix.isTotallyNonneg_transvection_succ_left`,
  `PaperLib.Matrix.isTotallyNonneg_transvection_left_succ`,
  `PaperLib.Matrix.isTotallyNonneg_transvection_of_succ_eq`
* `PaperLib.Matrix.IsTotallyNonneg.eq_zero_row_of_le_col_zero`,
  `PaperLib.Matrix.IsTotallyNonneg.ne_zero_of_row_succ_ne_zero`,
  `PaperLib.Matrix.IsTotallyNonneg.det_eq_zero_of_diag_eq_zero`,
  `PaperLib.Matrix.IsTotallyNonneg.diag_pos_of_det_ne_zero`,
  `PaperLib.Matrix.IsTotallyNonneg.diag_pos_of_isUnit`
* `PaperLib.Matrix.exists_isTotallyNonneg_and_not_fin_three`

## References

* S. M. Fallat and C. R. Johnson, *Totally Nonnegative Matrices*, Princeton University Press, 2011.
* A. Pinkus, *Totally Positive Matrices*, Cambridge University Press, 2010.
* C. Loewner, *On totally positive matrices*, Math. Z. 63 (1955), 338–340.
* T H Lenagan, A P Neate, *Factorisation of cross-symmetric, totally nonnegative matrices and an
  amazing matrix*, arXiv:2011.06980 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

private lemma strictMono_fin_self_eq_id {k : ℕ} (f : Fin k → Fin k) (hf : StrictMono f) :
    f = id :=
  hf.eq_of_range_eq strictMono_id
    ((Finite.surjective_of_injective hf.injective).range_eq.trans Set.range_id.symm)

private lemma strictMono_perm_eq_one {k : ℕ} (σ : Equiv.Perm (Fin k)) (hσ : StrictMono σ) :
    σ = 1 :=
  Equiv.ext (congrFun (strictMono_fin_self_eq_id σ hσ))

section Closure

variable {ι R : Type*} [LinearOrder ι] [CommRing R] [PartialOrder R]

/-- Every `Finset`-indexed square minor of a totally nonnegative matrix is nonnegative. -/
theorem IsTotallyNonneg.det_submatrix_finset_nonneg {A : Matrix ι ι R} (hA : A.IsTotallyNonneg)
    {k : ℕ} {I J : Finset ι} (hI : I.card = k) (hJ : J.card = k) :
    0 ≤ (A.submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).det :=
  hA (I.orderEmbOfFin hI).strictMono (J.orderEmbOfFin hJ).strictMono

/-- The full determinant of a finite totally nonnegative matrix is nonnegative. -/
theorem IsTotallyNonneg.det_nonneg [Fintype ι] {A : Matrix ι ι R} (hA : A.IsTotallyNonneg) :
    0 ≤ A.det := by
  let e : Fin (Fintype.card ι) ≃o ι := Fintype.orderIsoFinOfCardEq ι rfl
  rw [← det_submatrix_equiv_self e.toEquiv A]
  exact hA e.strictMono e.strictMono

variable [IsOrderedRing R]

/-- **Cauchy–Binet closure for total nonnegativity.** The product of two totally nonnegative
matrices over an ordered commutative ring is totally nonnegative. -/
theorem IsTotallyNonneg.mul_of_ordered [Fintype ι] {A B : Matrix ι ι R}
    (hA : A.IsTotallyNonneg) (hB : B.IsTotallyNonneg) : (A * B).IsTotallyNonneg := by
  intro k rows cols hrows hcols
  have hsub : (A * B).submatrix rows cols = A.submatrix rows id * B.submatrix id cols := by
    ext i j
    simp [Matrix.mul_apply]
  rw [hsub, det_mul_eq_sum_orderEmb]
  refine Finset.sum_nonneg fun e _ ↦ ?_
  have hAe : (A.submatrix rows id).submatrix id e = A.submatrix rows e := by
    ext i j
    rfl
  have hBe : (B.submatrix id cols).submatrix e id = B.submatrix e cols := by
    ext i j
    rfl
  rw [hAe, hBe]
  exact mul_nonneg (hA hrows e.strictMono) (hB e.strictMono hcols)

/-- Any natural power of a totally nonnegative matrix over an ordered commutative ring is totally
nonnegative. -/
theorem IsTotallyNonneg.pow [Fintype ι] {A : Matrix ι ι R} (hA : A.IsTotallyNonneg) (k : ℕ) :
    (A ^ k).IsTotallyNonneg := by
  induction k with
  | zero =>
    simpa only [pow_zero] using _root_.Matrix.IsTotallyNonneg.one
  | succ k ih =>
    rw [pow_succ]
    exact IsTotallyNonneg.mul_of_ordered ih hA

end Closure

/-- Characterization of total nonnegativity for `2 × 2` matrices over a linearly ordered
commutative ring: a `2 × 2` matrix is totally nonnegative if and only if all of its entries and its
determinant are nonnegative. -/
theorem isTotallyNonneg_fin_two_iff {R : Type*} [CommRing R] [LinearOrder R] [IsOrderedRing R]
    (A : Matrix (Fin 2) (Fin 2) R) :
    A.IsTotallyNonneg ↔ (∀ i j, 0 ≤ A i j) ∧ 0 ≤ A.det := by
  refine ⟨fun hA ↦ ⟨fun i j ↦ hA.nonneg i j, IsTotallyNonneg.det_nonneg hA⟩,
    fun ⟨hent, hdet⟩ ↦ ?_⟩
  intro k rows cols hrows hcols
  have hk : k ≤ 2 := by
    simpa using Fintype.card_le_of_injective rows hrows.injective
  interval_cases k
  · simp
  · simp [det_unique, hent]
  · rw [strictMono_fin_self_eq_id rows hrows, strictMono_fin_self_eq_id cols hcols]
    simpa using hdet

section Transvection

/-- A lower adjacent elementary bidiagonal matrix `transvection s j c = 1 + c • single s j 1`
(where `s = j + 1`) with `0 ≤ c` is totally nonnegative over any ordered commutative ring. -/
theorem isTotallyNonneg_transvection_succ_left {n : ℕ} {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {s j : Fin n} (hsj : (s : ℕ) = (j : ℕ) + 1) {c : R} (hc : 0 ≤ c) :
    (transvection s j c).IsTotallyNonneg := by
  intro k rows cols hrows hcols
  let M : Matrix (Fin k) (Fin k) R := (transvection s j c).submatrix rows cols
  have hM_apply : ∀ u v, M u v =
      (if rows u = cols v then 1 else 0) + (if rows u = s ∧ cols v = j then c else 0) := by
    intro u v
    simp only [M, submatrix_apply, transvection, Matrix.add_apply, Matrix.one_apply,
      Matrix.single, Matrix.of_apply, eq_comm (a := s), eq_comm (a := j)]
  have hnz_imp : ∀ σ : Equiv.Perm (Fin k),
      (∀ u : Fin k, rows (σ u) = cols u ∨ (rows (σ u) = s ∧ cols u = j)) → σ = 1 := by
    intro σ hσ
    apply strictMono_perm_eq_one σ
    intro u v huv
    have hcase_u := hσ u
    have hcase_v := hσ v
    have hc_lt : cols u < cols v := hcols huv
    rcases hcase_u with hu_eq | ⟨hus, huj⟩
    · rcases hcase_v with hv_eq | ⟨hvs, hvj⟩
      · exact hrows.lt_iff_lt.mp (hu_eq.symm ▸ hv_eq.symm ▸ hc_lt)
      · have hcu_lt : cols u < j := hvj ▸ hc_lt
        have hlt_s : rows (σ u) < s := by
          change (rows (σ u) : ℕ) < (s : ℕ)
          have h1 : (rows (σ u) : ℕ) = (cols u : ℕ) := congrArg Fin.val hu_eq
          have h2 : (cols u : ℕ) < (j : ℕ) := hcu_lt
          omega
        exact hrows.lt_iff_lt.mp (hvs.symm ▸ hlt_s)
    · rcases hcase_v with hv_eq | ⟨_, hvj⟩
      · have hgt_j : j < cols v := huj ▸ hc_lt
        have hlt_rv : s < rows (σ v) := by
          have hne_uv : σ u ≠ σ v := σ.injective.ne huv.ne
          have hne_s : rows (σ v) ≠ s := fun h ↦ hne_uv (hus.trans h.symm |> hrows.injective)
          have hne_val : (rows (σ v) : ℕ) ≠ (s : ℕ) := Fin.val_ne_of_ne hne_s
          have h1 : (rows (σ v) : ℕ) = (cols v : ℕ) := congrArg Fin.val hv_eq
          have h2 : (j : ℕ) < (cols v : ℕ) := hgt_j
          change (s : ℕ) < (rows (σ v) : ℕ)
          omega
        exact hrows.lt_iff_lt.mp (hus.symm ▸ hlt_rv)
      · exact absurd (hcols.injective (huj.trans hvj.symm)) huv.ne
  rw [Matrix.det_apply']
  have hsum : (∑ σ : Equiv.Perm (Fin k), ((σ.sign : ℤ) : R) * ∏ u : Fin k, M (σ u) u) =
      ∏ u : Fin k, M u u := by
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
    · simp
    · intro σ _ hσ_ne
      by_cases hcond : ∀ u : Fin k, rows (σ u) = cols u ∨ (rows (σ u) = s ∧ cols u = j)
      · exact absurd (hnz_imp σ hcond) hσ_ne
      · push Not at hcond
        obtain ⟨u, hu₁, hu₂⟩ := hcond
        have hM0 : M (σ u) u = 0 := by
          rw [hM_apply, ite_eq_right hu₁, ite_eq_right (fun ⟨h1, h2⟩ ↦ hu₂ h1 h2), zero_add]
        have hprod0 : (∏ x : Fin k, M (σ x) x) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ u) hM0
        rw [hprod0, mul_zero]
    · simp
  rw [hsum]
  refine Finset.prod_nonneg fun u _ ↦ ?_
  rw [hM_apply]
  refine add_nonneg ?_ ?_ <;> split_ifs <;> first | exact zero_le_one | exact le_rfl | exact hc

/-- An upper adjacent elementary bidiagonal matrix `transvection i t c = 1 + c • single i t 1`
(where `t = i + 1`) with `0 ≤ c` is totally nonnegative over any ordered commutative ring. -/
theorem isTotallyNonneg_transvection_left_succ {n : ℕ} {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {i t : Fin n} (hit : (t : ℕ) = (i : ℕ) + 1) {c : R} (hc : 0 ≤ c) :
    (transvection i t c).IsTotallyNonneg := by
  have htr : (transvection t i c)ᵀ = transvection i t c := by
    ext a b
    simp only [transpose_apply, transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single,
      Matrix.of_apply, eq_comm, and_comm]
  rw [← htr]
  exact (isTotallyNonneg_transvection_succ_left hit hc).transpose

/-- Any adjacent elementary transvection `transvection i j c = 1 + c • single i j 1`
(`(i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i`) with `0 ≤ c` is totally nonnegative. -/
theorem isTotallyNonneg_transvection_of_succ_eq {n : ℕ} {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {i j : Fin n} (hij : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) {c : R}
    (hc : 0 ≤ c) : (transvection i j c).IsTotallyNonneg :=
  hij.elim (fun h ↦ isTotallyNonneg_transvection_left_succ h.symm hc)
    (fun h ↦ isTotallyNonneg_transvection_succ_left h.symm hc)

end Transvection

section ZeroRowAndDiagPos

variable {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [NoZeroDivisors R]

/-- **Zero-row propagation in totally nonnegative matrices.** If `A` is totally nonnegative and
`s₁ < s₂` with `A s₁ j = 0` for all `j ≤ t` while `A s₂ t ≠ 0`, then row `s₁` of `A` is
identically zero. -/
theorem IsTotallyNonneg.eq_zero_row_of_le_col_zero {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsTotallyNonneg) {s₁ s₂ t : Fin n} (hs : s₁ < s₂) (hz : ∀ j ≤ t, A s₁ j = 0)
    (hne : A s₂ t ≠ 0) (j : Fin n) : A s₁ j = 0 := by
  by_cases hj : j ≤ t
  · exact hz j hj
  · have htj : t < j := lt_of_not_ge hj
    let r : Fin 2 → Fin n := ![s₁, s₂]
    let c : Fin 2 → Fin n := ![t, j]
    have hr : StrictMono r := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [r]
    have hc : StrictMono c := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [c]
    have hminor : 0 ≤ (A.submatrix r c).det := hA hr hc
    rw [Matrix.det_fin_two] at hminor
    have h1 : A s₁ t = 0 := hz t le_rfl
    have h2 : 0 ≤ A s₂ t := hA.nonneg s₂ t
    have h3 : 0 ≤ A s₁ j := hA.nonneg s₁ j
    simp only [submatrix_apply, r, c, Matrix.cons_val_zero, Matrix.cons_val_one, h1, zero_mul,
      zero_sub, Left.nonneg_neg_iff] at hminor
    have hmul0 : A s₁ j * A s₂ t = 0 := le_antisymm hminor (mul_nonneg h3 h2)
    exact (mul_eq_zero.mp hmul0).resolve_right hne

/-- In an invertible totally nonnegative matrix, no pair `s₁ < s₂` can satisfy `A s₁ j = 0` for
all `j ≤ t` while `A s₂ t ≠ 0`. Equivalently, if `A s₁ j = 0` for all `j < t` and `A s₂ t ≠ 0`,
then `A s₁ t ≠ 0`. -/
theorem IsTotallyNonneg.ne_zero_of_row_succ_ne_zero {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsTotallyNonneg) (hdet : A.det ≠ 0) {s₁ s₂ t : Fin n} (hs : s₁ < s₂)
    (hz : ∀ j < t, A s₁ j = 0) (hne : A s₂ t ≠ 0) : A s₁ t ≠ 0 := by
  intro hst
  have hzle : ∀ j ≤ t, A s₁ j = 0 := fun j hj ↦ by
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact hst
    · exact hz j hlt
  exact hdet (det_eq_zero_of_row_eq_zero s₁
    (IsTotallyNonneg.eq_zero_row_of_le_col_zero hA hs hzle hne))

private lemma det_eq_zero_of_block_zero {S : Type*} [CommRing S] {A : Matrix (Fin n) (Fin n) S}
    {P : Fin n → Prop} {Q : Fin n → Prop} [DecidablePred P] [DecidablePred Q]
    (hblock : ∀ i j, P i → Q j → A i j = 0)
    (hcard : Fintype.card {j // ¬ Q j} < Fintype.card {i // P i}) : A.det = 0 := by
  rw [Matrix.det_apply']
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have hex : ∃ i : Fin n, P (σ i) ∧ Q i := by
    by_contra hnot
    push Not at hnot
    let f : {a : Fin n // P a} → {j : Fin n // ¬ Q j} := fun ⟨a, ha⟩ ↦
      ⟨σ.symm a, fun hQ ↦ hnot (σ.symm a) (by simpa using ha) hQ⟩
    have hf : Function.Injective f := fun a b h ↦
      Subtype.ext (σ.symm.injective (congrArg (Subtype.val : {j : Fin n // ¬ Q j} → Fin n) h))
    exact absurd (Fintype.card_le_of_injective f hf) (not_le_of_gt hcard)
  obtain ⟨i, hiP, hiQ⟩ := hex
  have h0 : A (σ i) i = 0 := hblock (σ i) i hiP hiQ
  have hprod0 : (∏ x : Fin n, A (σ x) x) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) h0
  rw [hprod0, mul_zero]

private lemma card_subtype_lt_add_card_subtype_le (k : Fin n) :
    Fintype.card {j : Fin n // k < j} < Fintype.card {i : Fin n // k ≤ i} := by
  let f : {j : Fin n // k < j} → {i : Fin n // k ≤ i} := fun ⟨j, hj⟩ ↦ ⟨j, hj.le⟩
  have hf : Function.Injective f := fun a b h ↦
    Subtype.ext (congrArg (Subtype.val : {i : Fin n // k ≤ i} → Fin n) h)
  have hlt : (⟨k, le_rfl⟩ : {i : Fin n // k ≤ i}) ∉ Set.range f := by
    rintro ⟨⟨j, hj⟩, heq⟩
    have hval : j = k := congrArg Subtype.val heq
    exact lt_irrefl k (hval ▸ hj)
  exact Fintype.card_lt_of_injective_of_notMem f hf hlt

private lemma card_subtype_lt_add_card_subtype_le' (k : Fin n) :
    Fintype.card {j : Fin n // j < k} < Fintype.card {i : Fin n // i ≤ k} := by
  let f : {j : Fin n // j < k} → {i : Fin n // i ≤ k} := fun ⟨j, hj⟩ ↦ ⟨j, hj.le⟩
  have hf : Function.Injective f := fun a b h ↦
    Subtype.ext (congrArg (Subtype.val : {i : Fin n // i ≤ k} → Fin n) h)
  have hlt : (⟨k, le_rfl⟩ : {i : Fin n // i ≤ k}) ∉ Set.range f := by
    rintro ⟨⟨j, hj⟩, heq⟩
    have hval : j = k := congrArg Subtype.val heq
    exact lt_irrefl k (hval ▸ hj)
  exact Fintype.card_lt_of_injective_of_notMem f hf hlt

/-- If a totally nonnegative matrix over a strictly ordered integral domain has a vanishing diagonal
entry `A k k = 0`, then its determinant vanishes (`A.det = 0`). -/
theorem IsTotallyNonneg.det_eq_zero_of_diag_eq_zero {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsTotallyNonneg) {k : Fin n} (hk : A k k = 0) : A.det = 0 := by
  have hpair_lt : ∀ {i j : Fin n}, i < k → j < k → A i k = 0 ∨ A k j = 0 := by
    intro i j hik hjk
    let r : Fin 2 → Fin n := ![i, k]
    let c : Fin 2 → Fin n := ![j, k]
    have hr : StrictMono r := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [r]
    have hc : StrictMono c := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [c]
    have hm := hA hr hc
    rw [Matrix.det_fin_two] at hm
    simp only [submatrix_apply, r, c, Matrix.cons_val_zero, Matrix.cons_val_one, hk, mul_zero,
      zero_sub, Left.nonneg_neg_iff] at hm
    exact mul_eq_zero.mp (le_antisymm hm (mul_nonneg (hA.nonneg i k) (hA.nonneg k j)))
  have hpair_gt : ∀ {i j : Fin n}, k < i → k < j → A i k = 0 ∨ A k j = 0 := by
    intro i j hki hkj
    let r : Fin 2 → Fin n := ![k, i]
    let c : Fin 2 → Fin n := ![k, j]
    have hr : StrictMono r := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [r]
    have hc : StrictMono c := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [c]
    have hm := hA hr hc
    rw [Matrix.det_fin_two] at hm
    simp only [submatrix_apply, r, c, Matrix.cons_val_zero, Matrix.cons_val_one, hk, zero_mul,
      zero_sub, Left.nonneg_neg_iff] at hm
    have h0 : A k j * A i k = 0 := le_antisymm hm (mul_nonneg (hA.nonneg k j) (hA.nonneg i k))
    exact (mul_eq_zero.mp h0).symm
  by_cases hex_above : ∃ i₀ < k, A i₀ k ≠ 0
  · obtain ⟨i₀, hi₀_lt, hi₀_ne⟩ := hex_above
    have hrow_k_le : ∀ j ≤ k, A k j = 0 := fun j hj ↦ by
      rcases eq_or_lt_of_le hj with rfl | hjk
      · exact hk
      · exact (hpair_lt hi₀_lt hjk).resolve_left hi₀_ne
    by_cases hex_right : ∃ j₀ > k, A k j₀ ≠ 0
    · obtain ⟨j₀, hj₀_gt, hj₀_ne⟩ := hex_right
      have hcol_k_gt : ∀ i > k, A i k = 0 := fun i hi ↦
        (hpair_gt hi hj₀_gt).resolve_right hj₀_ne
      have hbot_left : ∀ i j, k ≤ i → j ≤ k → A i j = 0 := by
        intro i j hik hjk
        rcases eq_or_lt_of_le hik with rfl | hki
        · exact hrow_k_le j hjk
        · rcases eq_or_lt_of_le hjk with rfl | hjk'
          · exact hcol_k_gt i hki
          · let r : Fin 2 → Fin n := ![k, i]
            let c : Fin 2 → Fin n := ![j, j₀]
            have hr : StrictMono r := fun a b hab ↦ by
              fin_cases a <;> fin_cases b <;> simp_all [r]
            have hc : StrictMono c := fun a b hab ↦ by
              have hlt : j < j₀ := hjk'.trans hj₀_gt
              fin_cases a <;> fin_cases b <;> simp_all [c]
            have hm := hA hr hc
            rw [Matrix.det_fin_two] at hm
            simp only [submatrix_apply, r, c, Matrix.cons_val_zero, Matrix.cons_val_one,
              hrow_k_le j hjk'.le, zero_mul, zero_sub, Left.nonneg_neg_iff] at hm
            have h0 := le_antisymm hm (mul_nonneg (hA.nonneg k j₀) (hA.nonneg i j))
            exact (mul_eq_zero.mp h0).resolve_left hj₀_ne
      refine det_eq_zero_of_block_zero (P := (k ≤ ·)) (Q := (· ≤ k)) hbot_left ?_
      simpa only [not_le] using card_subtype_lt_add_card_subtype_le k
    · push Not at hex_right
      refine det_eq_zero_of_row_eq_zero k fun j ↦ ?_
      rcases le_or_gt j k with hjk | hkj
      · exact hrow_k_le j hjk
      · exact hex_right j hkj
  · push Not at hex_above
    by_cases hex_below : ∃ i₀ > k, A i₀ k ≠ 0
    · obtain ⟨i₀, hi₀_gt, hi₀_ne⟩ := hex_below
      have hrow_k_ge : ∀ j ≥ k, A k j = 0 := fun j hj ↦ by
        rcases eq_or_lt_of_le hj with rfl | hkj
        · exact hk
        · exact (hpair_gt hi₀_gt hkj).resolve_left hi₀_ne
      by_cases hex_left : ∃ j₀ < k, A k j₀ ≠ 0
      · obtain ⟨j₀, hj₀_lt, hj₀_ne⟩ := hex_left
        have htop_right : ∀ i j, i ≤ k → k ≤ j → A i j = 0 := by
          intro i j hik hkj
          rcases eq_or_lt_of_le hik with rfl | hik'
          · exact hrow_k_ge j hkj
          · rcases eq_or_lt_of_le hkj with rfl | hkj'
            · exact hex_above i hik'
            · let r : Fin 2 → Fin n := ![i, k]
              let c : Fin 2 → Fin n := ![j₀, j]
              have hr : StrictMono r := fun a b hab ↦ by
                fin_cases a <;> fin_cases b <;> simp_all [r]
              have hc : StrictMono c := fun a b hab ↦ by
                have hlt : j₀ < j := hj₀_lt.trans hkj'
                fin_cases a <;> fin_cases b <;> simp_all [c]
              have hm := hA hr hc
              rw [Matrix.det_fin_two] at hm
              simp only [submatrix_apply, r, c, Matrix.cons_val_zero, Matrix.cons_val_one,
                hrow_k_ge j hkj'.le, mul_zero, zero_sub, Left.nonneg_neg_iff] at hm
              have h0 := le_antisymm hm (mul_nonneg (hA.nonneg i j) (hA.nonneg k j₀))
              exact (mul_eq_zero.mp h0).resolve_right hj₀_ne
        refine det_eq_zero_of_block_zero (P := (· ≤ k)) (Q := (k ≤ ·)) htop_right ?_
        simpa only [not_le] using card_subtype_lt_add_card_subtype_le' k
      · push Not at hex_left
        refine det_eq_zero_of_row_eq_zero k fun j ↦ ?_
        rcases lt_or_ge j k with hjk | hkj
        · exact hex_left j hjk
        · exact hrow_k_ge j hkj
    · push Not at hex_below
      refine det_eq_zero_of_column_eq_zero k fun i ↦ ?_
      rcases lt_trichotomy i k with hik | rfl | hki
      · exact hex_above i hik
      · exact hk
      · exact hex_below i hki

/-- **Diagonal positivity for invertible totally nonnegative matrices** (Pinkus, Theorem 1.13):
every diagonal entry of a totally nonnegative matrix with nonzero determinant over a strictly
ordered integral domain is strictly positive. -/
theorem IsTotallyNonneg.diag_pos_of_det_ne_zero {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsTotallyNonneg) (hdet : A.det ≠ 0) (k : Fin n) : 0 < A k k :=
  lt_of_le_of_ne (hA.nonneg k k) fun h0 ↦
    hdet (IsTotallyNonneg.det_eq_zero_of_diag_eq_zero hA h0.symm)

/-- Every diagonal entry of a unit totally nonnegative matrix over a strictly ordered integral
domain is strictly positive. -/
theorem IsTotallyNonneg.diag_pos_of_isUnit {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsTotallyNonneg) (hunit : IsUnit A) (k : Fin n) : 0 < A k k :=
  IsTotallyNonneg.diag_pos_of_det_ne_zero hA ((isUnit_iff_isUnit_det A).mp hunit).ne_zero k

end ZeroRowAndDiagPos

section Witnesses

/-- Concrete `3 × 3` witnesses over `ℤ`: the lower bidiagonal matrix `transvection 1 0 1` is
totally nonnegative, whereas the non-adjacent transvection `transvection 0 2 1` fails total
nonnegativity (its `[0, 1 | 1, 2]` minor equals `-1`), demonstrating sharpness of the adjacency
hypothesis in `PaperLib.Matrix.isTotallyNonneg_transvection_of_succ_eq`. -/
theorem exists_isTotallyNonneg_and_not_fin_three :
    (∃ A : Matrix (Fin 3) (Fin 3) ℤ, A.IsTotallyNonneg ∧ A.det ≠ 0) ∧
      (∃ B : Matrix (Fin 3) (Fin 3) ℤ, ¬ B.IsTotallyNonneg) := by
  refine ⟨⟨transvection (1 : Fin 3) (0 : Fin 3) (1 : ℤ),
    isTotallyNonneg_transvection_succ_left rfl zero_le_one, ?_⟩,
    ⟨transvection (0 : Fin 3) (2 : Fin 3) (1 : ℤ), ?_⟩⟩
  · rw [det_transvection_of_ne (1 : Fin 3) (0 : Fin 3) (by decide) (1 : ℤ)]
    exact one_ne_zero
  · intro hB
    let r : Fin 2 → Fin 3 := ![0, 1]
    let c : Fin 2 → Fin 3 := ![1, 2]
    have hr : StrictMono r := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [r]
    have hc : StrictMono c := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [c]
    have hm := hB hr hc
    rw [Matrix.det_fin_two] at hm
    simp [r, c, transvection] at hm

end Witnesses

end PaperLib.Matrix
