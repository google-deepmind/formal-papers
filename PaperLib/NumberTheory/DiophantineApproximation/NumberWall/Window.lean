module

public import PaperLib.NumberTheory.DiophantineApproximation.NumberWall.Basic

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.GroupTheory.Perm.Inversion

/-!
# The Square Window Theorem, Inner Frame Ratio Law, and Higher Frame Constraints

This module develops the structural theory of windows in number walls over an arbitrary field `K`:
row-annihilating recurrences and discrepancy, the Square Window Theorem and window uniqueness, the
Inner Frame Geometric Ratio Theorem, and the Second and Third Frame Constraints.

## Main declarations

* `PaperLib.NumberWall.discrepancy`, `PaperLib.NumberWall.existsUnique_monic_recurrence`,
  `PaperLib.NumberWall.last_ne_zero_of_monic_recurrence`,
  `PaperLib.NumberWall.entry_pred_succ_eq_of_discrepancy`
* `PaperLib.NumberWall.square_window_theorem`,
  `PaperLib.NumberWall.exists_isWindow_of_entry_eq_zero`, `PaperLib.NumberWall.IsWindow.eq_of_mem`,
  `PaperLib.NumberWall.IsWindow.disjoint_or_eq`,
  `PaperLib.NumberWall.exists_isWindow_of_entry_eq_zero_of_bounded`
* `PaperLib.NumberWall.innerFrame_geometric_and_ratio_law`,
  `PaperLib.NumberWall.exists_innerFrame_ratios`
* `PaperLib.NumberWall.secondFrameConstraint`, `PaperLib.NumberWall.thirdFrameConstraint`,
  `PaperLib.NumberWall.thirdFrameConstraint_div`

## References

* J. H. Conway and R. K. Guy, *The Book of Numbers*, Springer, 1996,
  DOI: `10.1007/978-1-4612-4072-3`.
* G. Everest, A. van der Poorten, I. Shparlinski, and T. Ward, *Recurrence Sequences*,
  American Mathematical Society, 2003, DOI: `10.1090/surv/104`.
* J.-P. Allouche and J. Shallit, *Automatic Sequences*, Cambridge University Press, 2003,
  DOI: `10.1017/cbo9780511546563`.
* C. Krattenthaler, *Advanced Determinant Calculus*, The Andrews Festschrift, 2001,
  DOI: `10.1007/978-3-642-56513-7_17`; and *Advanced determinant calculus: A complement*,
  Linear Algebra and its Applications (2005), DOI: `10.1016/j.laa.2005.06.042`.
* W. B. Gragg, *The Padé Table and Its Relation to Certain Algorithms of Numerical Analysis*,
  SIAM Review (1972), DOI: `10.1137/1014001`.
* Samuel Garrett, Steven Robertson, *Counterexamples to the $p(t)$-adic Littlewood Conjecture
  Over Small Finite Fields*, arXiv:2405.14454 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.NumberWall

/-! ### 1. Discrepancy and monic row-annihilating recurrences -/

section Discrepancy
variable {R : Type*} [Semiring R]

/-- The linear recurrence discrepancy `∑ r : Fin (m₀ + 1), c r * S (t - r)` of a sequence
`S : ℤ → R` with respect to coefficients `c : Fin (m₀ + 1) → R` at index `t : ℤ`. -/
@[expose]
def discrepancy (S : ℤ → R) {m₀ : ℕ} (c : Fin (m₀ + 1) → R) (t : ℤ) : R :=
  ∑ r : Fin (m₀ + 1), c r * S (t - r)

/-- Definitional equation for `PaperLib.NumberWall.discrepancy`. -/
theorem discrepancy_def (S : ℤ → R) {m₀ : ℕ} (c : Fin (m₀ + 1) → R) (t : ℤ) :
    discrepancy S c t = ∑ r : Fin (m₀ + 1), c r * S (t - r) := rfl

@[simp, grind =]
theorem discrepancy_apply (S : ℤ → R) {m₀ : ℕ} (c : Fin (m₀ + 1) → R) (t : ℤ) :
    discrepancy S c t = ∑ r : Fin (m₀ + 1), c r * S (t - r) := rfl

/-- For `m₀ = 0` and `c 0 = 1`, `discrepancy S c t` reduces to `S t`. -/
theorem discrepancy_zero_order (S : ℤ → R) {c : Fin 1 → R} (hc0 : c 0 = 1) (t : ℤ) :
    discrepancy S c t = S t := by simp [discrepancy, hc0]
end Discrepancy

section RowTransformation
variable {R : Type*} [CommRing R]

private def combMat {m₀ : ℕ} (c : Fin (m₀ + 1) → R) (p N : ℕ) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦ if (i : ℕ) < p then
    if h : (i : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) - (i : ℕ) < m₀ + 1 then c ⟨(j : ℕ) - (i : ℕ), h.2⟩ else 0
  else if i = j then 1 else 0

private theorem det_combMat {m₀ : ℕ} {c : Fin (m₀ + 1) → R} (hc0 : c 0 = 1) (p N : ℕ) :
    (combMat c p N).det = 1 := by
  have htri : (combMat c p N).IsUpperTriangular := fun i j hij ↦ by
    have hlt : (j : ℕ) < (i : ℕ) := hij; simp only [combMat, Matrix.of_apply]
    split_ifs with h1 h2 h3 <;> [omega; rfl; exact absurd (congrArg Fin.val h3) (by omega); rfl]
  rw [Matrix.det_of_isUpperTriangular htri]; refine Finset.prod_eq_one fun i _ ↦ ?_
  simp only [combMat, Matrix.of_apply]; split_ifs with h1 h2 <;>
    [exact (congrArg c (Fin.ext (Nat.sub_self (i : ℕ)))).trans hc0; omega; rfl]

private theorem combMat_mul_apply {m₀ p N : ℕ} (S : ℤ → R) (c : Fin (m₀ + 1) → R) (n : ℤ)
    {M : Matrix (Fin N) (Fin N) R} (hpN : p + m₀ ≤ N)
    (hM : ∀ (s j : Fin N), (s : ℕ) < p + m₀ → M s j = S (n + (j : ℤ) - (s : ℤ))) (i j : Fin N) :
    (combMat c p N * M) i j =
      if (i : ℕ) < p then discrepancy S c (n + (j : ℤ) - (i : ℤ)) else M i j := by
  rw [Matrix.mul_apply]; split_ifs with hi
  · rw [discrepancy_apply]
    let pred : Fin N → Prop := fun s ↦ (i : ℕ) ≤ (s : ℕ) ∧ (s : ℕ) - (i : ℕ) < m₀ + 1
    have hterm : ∀ s : Fin N, combMat c p N i s * M s j =
        if h : pred s then c ⟨(s : ℕ) - (i : ℕ), h.2⟩ * S (n + (j : ℤ) - (s : ℕ)) else 0 :=
      fun s ↦ by
        simp only [combMat, Matrix.of_apply, hi, ↓reduceIte, pred]
        split_ifs with h <;> [rw [hM s j (by omega)]; simp]
    simp_rw [hterm]; symm
    have hrest : ∑ s ∈ Finset.univ.filter (fun s : Fin N ↦ ¬ pred s),
        (if h : pred s then c ⟨(s : ℕ) - (i : ℕ), h.2⟩ * S (n + (j : ℤ) - (s : ℕ)) else 0) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by
        simp only [dite_eq_right_of_eq_false (eq_false (Finset.mem_filter.mp hs).2)]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ pred, hrest, add_zero]
    refine Finset.sum_bij (fun r _ ↦ ⟨(i : ℕ) + (r : ℕ), by omega⟩)
      (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [pred]; omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun s hs ↦ ⟨⟨(s : ℕ) - (i : ℕ), (Finset.mem_filter.mp hs).2.2⟩, Finset.mem_univ _,
        Fin.ext (by have := (Finset.mem_filter.mp hs).2.1; dsimp; omega)⟩) fun r _ ↦ ?_
    dsimp only; split_ifs with hcond <;> [skip; (exfalso; dsimp only [pred] at hcond; omega)]
    rw [show (⟨(i : ℕ) + (r : ℕ) - (i : ℕ), hcond.2⟩ : Fin (m₀ + 1)) = r by ext; simp]
    congr 2; omega
  · rw [Finset.sum_eq_single i (fun s _ hsi ↦ by simp [combMat, hi, hsi.symm])
      (fun hnot ↦ absurd (Finset.mem_univ i) hnot)]; simp [combMat, hi]

private theorem combToeplitz_apply {m₀ : ℕ} (S : ℤ → R) (c : Fin (m₀ + 1) → R) (p k : ℕ)
    (hp : p + m₀ ≤ m₀ + k + 1) (n : ℤ) (i j : Fin (m₀ + k + 1)) :
    (combMat c p (m₀ + k + 1) * toeplitzSquare S n (m₀ + k)) i j =
      if (i : ℕ) < p then discrepancy S c (n + (j : ℤ) - (i : ℤ))
      else S (n + (j : ℤ) - (i : ℤ)) := combMat_mul_apply S c n hp (fun _ _ _ ↦ rfl) i j

private theorem combToeplitz_det {m₀ : ℕ} (S : ℤ → R) {c : Fin (m₀ + 1) → R} (hc0 : c 0 = 1)
    (p k : ℕ) (n : ℤ) :
    (combMat c p (m₀ + k + 1) * toeplitzSquare S n (m₀ + k)).det =
      entry S ((m₀ + k : ℕ) : ℤ) n := by
  rw [Matrix.det_mul, det_combMat hc0, one_mul, entry_ofNat]
end RowTransformation

section RecurrenceExistence
variable {K : Type*} [Field K]

/-- Given a topmost zero `(m₀, n₀)` (`entry S m₀ n₀ = 0` and `entry S (m₀ - 1) n₀ ≠ 0`), there
exists a unique monic linear recurrence `c : Fin (m₀ + 1) → K` (`c 0 = 1`) whose discrepancy
vanishes on `[n₀, n₀ + m₀]`. -/
theorem existsUnique_monic_recurrence (S : ℤ → K) (m₀ : ℕ) (n₀ : ℤ)
    (hzero : entry S m₀ n₀ = 0) (hne : entry S ((m₀ : ℤ) - 1) n₀ ≠ 0) :
    ∃! c : Fin (m₀ + 1) → K, c 0 = 1 ∧
      ∀ t : ℤ, n₀ ≤ t → t ≤ n₀ + m₀ → discrepancy S c t = 0 := by
  cases m₀ with
  | zero =>
    refine ⟨fun _ ↦ 1, ⟨rfl, fun t ht1 ht2 ↦ ?_⟩, fun c' ⟨hc0, _⟩ ↦ by
      ext i; rw [Fin.eq_zero i, hc0]⟩
    obtain rfl : t = n₀ := by omega
    simpa using hzero
  | succ m' =>
    have hdetA : (toeplitzSquare S n₀ (m' + 1)).det = 0 := by rwa [entry_ofNat] at hzero
    have hdetB : (toeplitzSquare S n₀ m').det ≠ 0 := by
      rwa [show ((m' + 1 : ℕ) : ℤ) - 1 = (m' : ℤ) by omega, entry_ofNat] at hne
    obtain ⟨w, hw0, hwvec⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdetA
    have hw_zero_ne : w 0 ≠ 0 := fun h0 ↦ by
      let w' : Fin (m' + 1) → K := fun r ↦ w r.succ
      have hw'ne : w' ≠ 0 := fun hw'0 ↦ hw0 (funext fun i ↦ Fin.cases h0 (congrFun hw'0) i)
      have hw'vec : Matrix.vecMul w' (toeplitzSquare S n₀ m') = 0 := by
        ext j; have hcol : Matrix.vecMul w (toeplitzSquare S n₀ (m' + 1)) j.succ = 0 :=
          congrFun hwvec j.succ
        rw [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, h0, zero_mul, zero_add] at hcol
        rw [Matrix.vecMul, dotProduct, Pi.zero_apply, ← hcol]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [w', toeplitzSquare_apply, Fin.val_succ, Nat.cast_add, Nat.cast_one]
        congr 2; omega
      exact hw'ne (Matrix.eq_zero_of_vecMul_eq_zero hdetB hw'vec)
    let c : Fin (m' + 2) → K := (w 0)⁻¹ • w
    have hc0 : c 0 = 1 := by simp [c, inv_mul_cancel₀ hw_zero_ne]
    have hcd : ∀ t : ℤ, n₀ ≤ t → t ≤ n₀ + (m' + 1 : ℕ) → discrepancy S c t = 0 := fun t ht1 ht2 ↦ by
      let j : Fin (m' + 2) := ⟨(t - n₀).toNat, by omega⟩
      have hcol0 : Matrix.vecMul w (toeplitzSquare S n₀ (m' + 1)) j = 0 := congrFun hwvec j
      rw [discrepancy_apply, ← show n₀ + (j : ℤ) = t by simp [j]; omega,
        show ∑ r : Fin (m' + 2), c r * S (n₀ + (j : ℤ) - r) =
          (w 0)⁻¹ * Matrix.vecMul w (toeplitzSquare S n₀ (m' + 1)) j by
            rw [Matrix.vecMul, dotProduct, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ ↦ by simp [c, mul_assoc], hcol0, mul_zero]
    refine ⟨c, ⟨hc0, hcd⟩, fun c' ⟨hc'0, hc'd⟩ ↦ ?_⟩
    let δ : Fin (m' + 1) → K := fun r ↦ c' r.succ - c r.succ
    have hδ : Matrix.vecMul δ (toeplitzSquare S n₀ m') = 0 := by
      ext j; have hsub := sub_eq_zero.mpr
        ((hc'd (n₀ + j.succ) (by omega) (by have := j.succ.isLt; omega)).trans
          (hcd (n₀ + j.succ) (by omega) (by have := j.succ.isLt; omega)).symm)
      rw [discrepancy_apply, discrepancy_apply, ← Finset.sum_sub_distrib, Fin.sum_univ_succ,
        ← sub_mul, hc'0, hc0, sub_self, zero_mul, zero_add] at hsub
      rw [Matrix.vecMul, dotProduct, Pi.zero_apply, ← hsub]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [toeplitzSquare_apply, show n₀ + (j : ℤ) - (i : ℤ) = n₀ + (j.succ : ℤ) - (i.succ : ℤ) by
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; omega, sub_mul]
    have hδ0 := Matrix.eq_zero_of_vecMul_eq_zero hdetB hδ
    exact funext fun i ↦ Fin.cases (hc'0.trans hc0.symm) (fun r ↦ sub_eq_zero.mp (congrFun hδ0 r)) i

/-- Under the hypotheses of `existsUnique_monic_recurrence`, the trailing coefficient
`c (Fin.last m₀)` is necessarily nonzero. -/
theorem last_ne_zero_of_monic_recurrence (S : ℤ → K) (m₀ : ℕ) (n₀ : ℤ)
    {c : Fin (m₀ + 1) → K} (hc0 : c 0 = 1)
    (hd : ∀ t : ℤ, n₀ ≤ t → t ≤ n₀ + m₀ → discrepancy S c t = 0)
    (hne : entry S ((m₀ : ℤ) - 1) n₀ ≠ 0) : c (Fin.last m₀) ≠ 0 := by
  cases m₀ with
  | zero => simp [hc0]
  | succ m' =>
    intro hlast; have hdetB : (toeplitzSquare S n₀ m').det ≠ 0 := by
      rwa [show ((m' + 1 : ℕ) : ℤ) - 1 = (m' : ℤ) by omega, entry_ofNat] at hne
    let c' : Fin (m' + 1) → K := fun r ↦ c r.castSucc
    have hc'0 : c' ≠ 0 := fun h0 ↦ one_ne_zero (hc0.symm.trans (congrFun h0 0))
    have hvec : Matrix.vecMul c' (toeplitzSquare S n₀ m') = 0 := by
      ext j; have hj := hd (n₀ + j) (by omega) (by have := j.isLt; omega)
      rw [discrepancy_apply, Fin.sum_univ_castSucc, hlast, zero_mul, add_zero] at hj
      rw [Matrix.vecMul, dotProduct, Pi.zero_apply, ← hj]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [c', toeplitzSquare_apply]
    exact hc'0 (Matrix.eq_zero_of_vecMul_eq_zero hdetB hvec)

private def blockSwap (a b : ℕ) : Equiv.Perm (Fin (a + b)) :=
  finAddFlip.trans (finCongr (Nat.add_comm b a))

private theorem sign_blockSwap (a b : ℕ) :
    Equiv.Perm.sign (blockSwap a b) = (-1 : ℤˣ) ^ (a * b) := by
  simpa [blockSwap] using TauCeti.sign_finAddFlip_trans_finCongr a b

private theorem blockSwap_val_lt {a b : ℕ} {i : Fin (a + b)} (h : (i : ℕ) < a) :
    (blockSwap a b i : ℕ) = b + (i : ℕ) := by
  rw [show i = Fin.castAdd b ⟨i, h⟩ from Fin.ext rfl, blockSwap, Equiv.trans_apply,
    finAddFlip_apply_castAdd]; simp

private theorem blockSwap_val_ge {a b : ℕ} {i : Fin (a + b)} (h : a ≤ (i : ℕ)) :
    (blockSwap a b i : ℕ) = (i : ℕ) - a := by
  rw [show i = Fin.natAdd a ⟨(i : ℕ) - a, by have := i.isLt; omega⟩ from Fin.ext (by simp; omega),
    blockSwap, Equiv.trans_apply, finAddFlip_apply_natAdd]; simp

private theorem det_shift_companion (S : ℤ → K) (m' : ℕ) {c : Fin (m' + 2) → K} (hc0 : c 0 = 1)
    (t : ℤ) (ht : ∀ i : Fin (m' + 1), discrepancy S c (t + (m' + 1 : ℕ) - (i : ℤ)) = 0) :
    (toeplitzSquare S (t + 1) m').det =
      (-1 : K) ^ (m' + 1) * c (Fin.last (m' + 1)) * (toeplitzSquare S t m').det := by
  let A := toeplitzSquare S (t + 1) m'; let B := toeplitzSquare S t m'; let σ := blockSwap m' 1
  let coeff : Fin (m' + 1) → K := fun j ↦ if h : (j : ℕ) = m' then 1 else c ⟨m' - (j : ℕ), by omega⟩
  have hcol : (fun i : Fin (m' + 1) ↦ ∑ j : Fin (m' + 1), coeff j • A i j) =
      fun i : Fin (m' + 1) ↦ (-c (Fin.last (m' + 1))) * B i 0 := by
    ext i; have hti := ht i; rw [discrepancy_apply, Fin.sum_univ_castSucc] at hti
    have hsum_eq : ∑ j : Fin (m' + 1), coeff j • A i j =
        ∑ r : Fin (m' + 1), c r.castSucc * S (t + (m' + 1 : ℕ) - (i : ℤ) - r) := by
      refine Finset.sum_bij (fun j _ ↦ ⟨m' - (j : ℕ), by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun r _ ↦ ⟨⟨m' - (r : ℕ), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
        fun j _ ↦ ?_
      dsimp only; by_cases hj : (j : ℕ) = m'
      · rw [show (⟨m' - (j : ℕ), by omega⟩ : Fin (m' + 1)) = 0 from Fin.ext (by dsimp; omega),
          Fin.castSucc_zero, hc0, one_mul]
        simp only [coeff, hj, ↓reduceDIte, one_smul, A, toeplitzSquare_apply]; congr 1; omega
      · simp only [coeff, hj, ↓reduceDIte, smul_eq_mul, A, toeplitzSquare_apply]; congr 2; omega
    simp only [Fin.val_castSucc, Fin.val_last] at hti hsum_eq
    rw [hsum_eq, eq_neg_of_add_eq_zero_left hti]
    simp only [B, toeplitzSquare_apply, Fin.val_zero, Nat.cast_zero, add_zero]
    rw [show t + (m' + 1 : ℕ) - (i : ℤ) - (m' + 1 : ℕ) = t - (i : ℤ) by omega]; ring
  rw [show A.det = (A.updateCol (Fin.last m') fun i ↦ ∑ j, coeff j • A i j).det by
      rw [Matrix.det_updateCol_sum A (Fin.last m') coeff,
        show coeff (Fin.last m') = 1 by simp [coeff], one_smul], hcol,
    show A.updateCol (Fin.last m') (fun i ↦ -c (Fin.last (m' + 1)) * B i 0) =
      (B.updateCol 0 fun i ↦ -c (Fin.last (m' + 1)) * B i 0).submatrix id σ by
      ext i j; refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp [show σ (Fin.last m') = 0 from Fin.ext (by rw [blockSwap_val_ge (by simp)]; simp)]
      · have hσs : σ j'.castSucc = j'.succ :=
          Fin.ext (by rw [blockSwap_val_lt j'.isLt]; simp; omega)
        simp only [Matrix.updateCol_ne j'.castSucc_lt_last.ne, Matrix.submatrix_apply, id_eq, hσs,
          Matrix.updateCol_ne (Fin.succ_ne_zero j'), A, B, toeplitzSquare_apply, Fin.val_castSucc,
          Fin.val_succ, Nat.cast_add, Nat.cast_one]; congr 1; omega,
    Matrix.det_permute', sign_blockSwap,
    show B.updateCol 0 (fun i ↦ -c (Fin.last (m' + 1)) * B i 0) =
      B.updateCol 0 ((-c (Fin.last (m' + 1))) • fun i ↦ B i 0) from rfl,
    Matrix.det_updateCol_smul, Matrix.updateCol_eq_self]
  simp only [mul_one, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow,
    Int.cast_neg, Int.cast_one, pow_succ']; ring

/-- Companion shift law along row `m₀ - 1`: whenever `discrepancy S c` vanishes on `[n_L, n_R]`
and `n_L - 1 ≤ t`, `t + m₀ ≤ n_R`, advancing column `t` by `1` multiplies row `m₀ - 1` by
`(-1) ^ m₀ * c (Fin.last m₀)`. -/
theorem entry_pred_succ_eq_of_discrepancy (S : ℤ → K) {m₀ : ℕ} {c : Fin (m₀ + 1) → K}
    (hc0 : c 0 = 1) {n_L n_R t : ℤ} (hd : ∀ u : ℤ, n_L ≤ u → u ≤ n_R → discrepancy S c u = 0)
    (ht1 : n_L - 1 ≤ t) (ht2 : t + m₀ ≤ n_R) :
    entry S ((m₀ : ℤ) - 1) (t + 1) =
      ((-1 : K) ^ m₀ * c (Fin.last m₀)) * entry S ((m₀ : ℤ) - 1) t := by
  cases m₀ with
  | zero => simp [hc0]
  | succ m' =>
    rw [show ((m' + 1 : ℕ) : ℤ) - 1 = (m' : ℤ) by omega, entry_ofNat, entry_ofNat]
    exact det_shift_companion S m' hc0 t fun i ↦ hd _ (by have := i.isLt; omega) (by omega)
end RecurrenceExistence

/-! ### 2. Block-determinant helpers and zero-square / inner-frame evaluations -/

section BlockHelpers
private theorem det_blockSwap_cols {R : Type*} [CommRing R] {a b : ℕ}
    (M : Matrix (Fin (a + b)) (Fin (a + b)) R) :
    M.det = (-1 : R) ^ (a * b) * (M.submatrix id (blockSwap a b)).det := by
  rw [Matrix.det_permute', sign_blockSwap]; simp only [Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

private theorem det_blockSwap_rows {R : Type*} [CommRing R] {a b : ℕ}
    (M : Matrix (Fin (a + b)) (Fin (a + b)) R) :
    M.det = (-1 : R) ^ (a * b) * (M.submatrix (blockSwap a b) id).det := by
  rw [Matrix.det_permute, sign_blockSwap]; simp only [Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

private theorem det_eq_zero_of_supported {K : Type*} [Field K] {m₀ k : ℕ}
    (M : Matrix (Fin (m₀ + k + 1)) (Fin (m₀ + k + 1)) K) (B : Finset (Fin (m₀ + k + 1)))
    (hB : B.card ≤ k) (hsupp : ∀ i j : Fin (m₀ + k + 1), (i : ℕ) ≤ k → j ∉ B → M i j = 0) :
    M.det = 0 := by
  classical
  let eB : Fin B.card ≃ B := (finCongr (Fintype.card_coe B).symm).trans (Fintype.equivFin B).symm
  let Q : Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
    Matrix.of fun i j ↦ if h : (j : ℕ) < B.card then M ⟨i, by omega⟩ (eB ⟨j, h⟩).val else 0
  have hQdet : Q.det = 0 := by
    rw [← Matrix.det_transpose]; refine Matrix.det_eq_zero_of_row_eq_zero (Fin.last k) fun i ↦ ?_
    simp only [Matrix.transpose_apply, Q, Matrix.of_apply, Fin.val_last]; split_ifs <;> [omega; rfl]
  obtain ⟨w, hw0, hwvec⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hQdet
  let w' : Fin (m₀ + k + 1) → K := fun i ↦ if h : (i : ℕ) < k + 1 then w ⟨i, h⟩ else 0
  have hw'0 : w' ≠ 0 := fun h0 ↦ hw0 <| funext fun i ↦ by
    simpa only [w', i.isLt, ↓reduceDIte, Pi.zero_apply] using congrFun h0 ⟨i, by omega⟩
  refine Matrix.exists_vecMul_eq_zero_iff.mp ⟨w', hw'0, ?_⟩; ext j
  have hrest : ∑ i ∈ Finset.univ.filter (fun i : Fin (m₀ + k + 1) ↦ ¬ ((i : ℕ) < k + 1)),
      w' i * M i j = 0 := Finset.sum_eq_zero fun i hi ↦ by
    simp only [w', (Finset.mem_filter.mp hi).2, ↓reduceDIte, zero_mul]
  rw [Matrix.vecMul, dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin (m₀ + k + 1) ↦ (i : ℕ) < k + 1), hrest, add_zero]
  by_cases hj : j ∈ B
  · let bj : Fin B.card := eB.symm ⟨j, hj⟩
    have hj_eq : (eB ⟨bj, by omega⟩).val = j := by
      rw [show (⟨bj, by omega⟩ : Fin B.card) = bj from Fin.ext rfl, eB.apply_symm_apply]
    rw [show ∑ i ∈ Finset.univ.filter (fun i : Fin (m₀ + k + 1) ↦ (i : ℕ) < k + 1),
        w' i * M i j = ∑ i : Fin (k + 1), w i * Q i ⟨bj, by omega⟩ from
      Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ ↦ ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
        fun i hi ↦ by simp only [w', Q, Matrix.of_apply, (Finset.mem_filter.mp hi).2, bj.isLt,
          ↓reduceDIte, hj_eq]]
    exact congrFun hwvec ⟨bj, by omega⟩
  · exact Finset.sum_eq_zero fun i hi ↦ by
      rw [hsupp i j (by have := (Finset.mem_filter.mp hi).2; omega) hj, mul_zero]

private theorem entry_eq_zero_of_range {K : Type*} [Field K] (S : ℤ → K)
    {m₀ : ℕ} {c : Fin (m₀ + 1) → K} (hc0 : c 0 = 1) {n_L : ℤ} {l : ℕ}
    (hd : ∀ t : ℤ, n_L ≤ t → t ≤ n_L + m₀ + l - 1 → discrepancy S c t = 0)
    {k s : ℕ} (hk : k < l) (hs : s < l) : entry S ((m₀ + k : ℕ) : ℤ) (n_L + s) = 0 := by
  rw [← combToeplitz_det S hc0 (k + 1) k (n_L + s)]
  set M' := combMat c (k + 1) (m₀ + k + 1) * toeplitzSquare S (n_L + s) (m₀ + k)
  let B1 := Finset.univ.filter fun j : Fin (m₀ + k + 1) ↦ (j : ℤ) < (k : ℤ) - s
  let B2 := Finset.univ.filter fun j : Fin (m₀ + k + 1) ↦ (m₀ : ℤ) + l - s ≤ (j : ℤ)
  have hcard1 : B1.card ≤ k - s :=
    (Finset.card_le_card (t := Finset.univ.filter fun j : Fin (m₀ + k + 1) ↦ (j : ℕ) < k - s)
      fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := (Finset.mem_filter.mp hj).2; omega⟩).trans
      (by rw [Fin.card_filter_val_lt]; exact Nat.min_le_right _ _)
  have hcard2 : B2.card ≤ (k + s + 1) - l := by
    rw [← Finset.card_range ((k + s + 1) - l)]
    refine Finset.card_le_card_of_injOn (fun j : Fin (m₀ + k + 1) ↦ (j : ℕ) - (m₀ + l - s))
      (fun j hj ↦ by
        have := (Finset.mem_filter.mp hj).2; have := j.isLt
        simp only [Finset.mem_coe, Finset.mem_range]; omega)
      fun a ha b hb hab ↦ Fin.ext (by
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
        dsimp at hab; omega)
  refine det_eq_zero_of_supported M' (B1 ∪ B2)
    (by have := Finset.card_union_le B1 B2; omega) fun i j hi hj ↦ ?_
  dsimp only [M']; rw [combToeplitz_apply S c (k + 1) k (by omega)]
  simp only [B1, B2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
    not_lt, not_le] at hj
  simp only [Nat.lt_succ_of_le hi, ↓reduceIte]; exact hd _ (by omega) (by omega)

private theorem det_diagBot {K : Type*} [Field K] {a b : ℕ}
    (M : Matrix (Fin (a + b)) (Fin (a + b)) K) (δ : K)
    (hur : ∀ i : Fin a, ∀ j : Fin b, M (Fin.castAdd b i) (Fin.natAdd a j) = 0)
    (htri_or : (∀ i j : Fin a, (i : ℕ) < (j : ℕ) → M (Fin.castAdd b i) (Fin.castAdd b j) = 0) ∨
               (∀ i j : Fin a, (j : ℕ) < (i : ℕ) → M (Fin.castAdd b i) (Fin.castAdd b j) = 0))
    (hdiag : ∀ i : Fin a, M (Fin.castAdd b i) (Fin.castAdd b i) = δ) :
    M.det = δ ^ a * (M.submatrix (Fin.natAdd a) (Fin.natAdd a)).det := by
  let p : Fin (a + b) → Prop := fun i ↦ (i : ℕ) < a
  have hzero : ∀ i, p i → ∀ j, ¬ p j → M i j = 0 := fun i hi j hj ↦ by
    have hj_lt : (j : ℕ) - a < b := by have := j.isLt; simp only [p, not_lt] at hj; omega
    rw [show i = Fin.castAdd b ⟨i, hi⟩ from Fin.ext rfl, show j = Fin.natAdd a ⟨(j : ℕ) - a, hj_lt⟩
      from Fin.ext (by simp only [Fin.val_natAdd]; simp only [p, not_lt] at hj; omega)]
    exact hur _ _
  rw [Matrix.twoBlockTriangular_det' M p hzero]
  let e1 : Fin a ≃ { i : Fin (a + b) // p i } :=
    ⟨fun i ↦ ⟨Fin.castAdd b i, i.isLt⟩, fun i ↦ ⟨i.val, i.property⟩,
      fun _ ↦ Fin.ext rfl, fun _ ↦ Subtype.ext (Fin.ext rfl)⟩
  let e2 : Fin b ≃ { i : Fin (a + b) // ¬ p i } :=
    ⟨fun j ↦ ⟨Fin.natAdd a j, not_lt.mpr (Nat.le_add_right a j)⟩,
      fun j ↦ ⟨(j.val : ℕ) - a, by
        have := j.property; have := j.val.isLt; simp only [p, not_lt] at *; omega⟩,
      fun _ ↦ Fin.ext (by simp),
      fun j ↦ Subtype.ext (Fin.ext (by
        have := j.property; simp only [p, not_lt] at this; dsimp; omega))⟩
  rw [← Matrix.det_submatrix_equiv_self e1, ← Matrix.det_submatrix_equiv_self e2]
  have hdet1 : ((M.toBlock p p).submatrix e1 e1).det = δ ^ a := by
    rcases htri_or with hlow | hupp
    · have htri : ((M.toBlock p p).submatrix e1 e1).IsLowerTriangular :=
        fun i j hij ↦ hlow i j hij
      rw [Matrix.det_of_isLowerTriangular _ htri]
      simp_rw [show ∀ i : Fin a, ((M.toBlock p p).submatrix e1 e1) i i = δ from hdiag,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · have htri : ((M.toBlock p p).submatrix e1 e1).IsUpperTriangular :=
        fun i j hij ↦ hupp i j hij
      rw [Matrix.det_of_isUpperTriangular htri]
      simp_rw [show ∀ i : Fin a, ((M.toBlock p p).submatrix e1 e1) i i = δ from hdiag,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hdet1]; rfl

private theorem det_upperRight {K : Type*} [Field K] {a b : ℕ}
    (N : Matrix (Fin (a + b)) (Fin (a + b)) K) (β : K)
    (hleft : ∀ (i : Fin a) (j : Fin b), N (Fin.castAdd b i) ⟨j, by omega⟩ = 0)
    (hupp : ∀ i j : Fin a, (j : ℕ) < (i : ℕ) → N (Fin.castAdd b i) ⟨b + j, by omega⟩ = 0)
    (hdiag : ∀ i : Fin a, N (Fin.castAdd b i) ⟨b + i, by omega⟩ = β) :
    N.det = (-1 : K) ^ (a * b) * β ^ a *
      (N.submatrix (Fin.natAdd a) (fun j : Fin b ↦ ⟨j, by omega⟩)).det := by
  have hbs_lt : ∀ j : Fin a, blockSwap a b (Fin.castAdd b j) = ⟨b + j, by omega⟩ :=
    fun j ↦ Fin.ext (blockSwap_val_lt j.isLt)
  have hbs_ge : ∀ j : Fin b, blockSwap a b (Fin.natAdd a j) = ⟨j, by omega⟩ :=
    fun j ↦ Fin.ext (by rw [blockSwap_val_ge (Nat.le_add_right a j)]; simp)
  rw [det_blockSwap_cols, mul_assoc]; congr 1
  rw [det_diagBot (N.submatrix id (blockSwap a b)) β (fun i j ↦ by simp [hbs_ge, hleft])
    (Or.inr fun i j hij ↦ by simp [hbs_lt, hupp i j hij]) (fun i ↦ by simp [hbs_lt, hdiag])]
  congr 2; ext i j; simp [hbs_ge]

private theorem det_bot_toeplitz {R : Type*} [CommRing R] (S : ℤ → R) (n : ℤ) (m₀ : ℕ)
    {M : Matrix (Fin m₀) (Fin m₀) R} (hM : ∀ i j : Fin m₀, M i j = S (n + (j : ℤ) - (i : ℤ))) :
    M.det = entry S ((m₀ : ℤ) - 1) n := by
  cases m₀ with
  | zero => simp
  | succ m' =>
    rw [show M = toeplitzSquare S n m' from Matrix.ext hM,
      show ((m' + 1 : ℕ) : ℤ) - 1 = (m' : ℤ) by omega, entry_ofNat]

private theorem entry_left_edge {K : Type*} [Field K] (S : ℤ → K)
    {m₀ : ℕ} {c : Fin (m₀ + 1) → K} (hc0 : c 0 = 1) {n_L : ℤ} {l : ℕ}
    (hd : ∀ t : ℤ, n_L ≤ t → t ≤ n_L + m₀ + l - 1 → discrepancy S c t = 0) {k : ℕ} (hk : k ≤ l) :
    entry S ((m₀ + k : ℕ) : ℤ) (n_L - 1) =
      (discrepancy S c (n_L - 1)) ^ (k + 1) * entry S ((m₀ : ℤ) - 1) (n_L - 1) := by
  rw [← combToeplitz_det S hc0 (k + 1) k (n_L - 1)]
  set M' := combMat c (k + 1) (m₀ + k + 1) * toeplitzSquare S (n_L - 1) (m₀ + k)
  let e_dim : Fin ((k + 1) + m₀) ≃ Fin (m₀ + k + 1) := finCongr (by omega)
  have htop : ∀ (i : Fin (k + 1)) (j : Fin ((k + 1) + m₀)),
      (M'.submatrix e_dim e_dim) (Fin.castAdd m₀ i) j =
        discrepancy S c (n_L - 1 + (j : ℤ) - (i : ℤ)) := fun i j ↦ by
    simp [M', combToeplitz_apply S c (k + 1) k (by omega), e_dim, i.isLt]
  rw [← Matrix.det_submatrix_equiv_self e_dim M',
    det_diagBot (M'.submatrix e_dim e_dim) (discrepancy S c (n_L - 1))
      (fun i j ↦ by rw [htop]; exact hd _ (by simp; omega) (by simp; omega))
      (Or.inl fun i j hij ↦ by rw [htop]; exact hd _ (by simp; omega) (by simp; omega))
      (fun i ↦ by rw [htop]; simp)]
  congr 1; refine det_bot_toeplitz S (n_L - 1) m₀ fun i j ↦ ?_
  simp only [Matrix.submatrix_apply, M', combToeplitz_apply S c (k + 1) k (by omega), e_dim,
    finCongr_apply, Fin.val_cast, Fin.val_natAdd, Nat.not_lt.mpr (Nat.le_add_right (k + 1) i),
    ↓reduceIte]; congr 1; omega

private theorem entry_right_edge {K : Type*} [Field K] (S : ℤ → K)
    {m₀ : ℕ} {c : Fin (m₀ + 1) → K} (hc0 : c 0 = 1) {n_L : ℤ} {l : ℕ}
    (hd : ∀ t : ℤ, n_L ≤ t → t ≤ n_L + m₀ + l - 1 → discrepancy S c t = 0) {k : ℕ} (hk : k ≤ l) :
    entry S ((m₀ + k : ℕ) : ℤ) (n_L + l) =
      (-1 : K) ^ ((k + 1) * m₀) * (discrepancy S c (n_L + m₀ + l)) ^ (k + 1) *
        entry S ((m₀ : ℤ) - 1) (n_L + l - k - 1) := by
  rw [← combToeplitz_det S hc0 (k + 1) k (n_L + l)]
  set M' := combMat c (k + 1) (m₀ + k + 1) * toeplitzSquare S (n_L + l) (m₀ + k)
  let e_dim : Fin ((k + 1) + m₀) ≃ Fin (m₀ + k + 1) := finCongr (by omega)
  have htop : ∀ (i : Fin (k + 1)) (j : Fin ((k + 1) + m₀)),
      (M'.submatrix e_dim e_dim) (Fin.castAdd m₀ i) j =
        discrepancy S c (n_L + l + (j : ℤ) - (i : ℤ)) := fun i j ↦ by
    simp [M', combToeplitz_apply S c (k + 1) k (by omega), e_dim, i.isLt]
  rw [← Matrix.det_submatrix_equiv_self e_dim M',
    det_upperRight (M'.submatrix e_dim e_dim) (discrepancy S c (n_L + m₀ + l))
      (fun i j ↦ by rw [htop]; exact hd _ (by simp; omega) (by simp; omega))
      (fun i j hij ↦ by rw [htop]; exact hd _ (by simp; omega) (by simp; omega))
      (fun i ↦ by rw [htop]; congr 1; simp; omega)]
  congr 1; refine det_bot_toeplitz S (n_L + l - k - 1) m₀ fun i j ↦ ?_
  simp only [Matrix.submatrix_apply, M', combToeplitz_apply S c (k + 1) k (by omega), e_dim,
    finCongr_apply, Fin.val_cast, Fin.val_natAdd, Nat.not_lt.mpr (Nat.le_add_right (k + 1) i),
    ↓reduceIte]; congr 1; omega

private theorem entry_bottom_edge {K : Type*} [Field K] (S : ℤ → K)
    {m₀ : ℕ} {c : Fin (m₀ + 1) → K} (hc0 : c 0 = 1) {n_L : ℤ} {l : ℕ}
    (hd : ∀ t : ℤ, n_L ≤ t → t ≤ n_L + m₀ + l - 1 → discrepancy S c t = 0) {s : ℕ} (hs : s ≤ l) :
    entry S ((m₀ + l : ℕ) : ℤ) (n_L + l - s) =
      (-1 : K) ^ ((s + m₀) * (l - s + 1)) * (discrepancy S c (n_L - 1)) ^ s *
        (discrepancy S c (n_L + m₀ + l)) ^ (l - s + 1) * entry S ((m₀ : ℤ) - 1) (n_L - 1) := by
  rw [← combToeplitz_det S hc0 (l + 1) l (n_L + l - s)]
  set M' := combMat c (l + 1) (m₀ + l + 1) * toeplitzSquare S (n_L + l - s) (m₀ + l)
  let r := l - s; let e_dim : Fin ((r + 1) + (s + m₀)) ≃ Fin (m₀ + l + 1) := finCongr (by omega)
  have htop1 : ∀ (i : Fin (r + 1)) (j : Fin ((r + 1) + (s + m₀))),
      (M'.submatrix e_dim e_dim) (Fin.castAdd (s + m₀) i) j =
        discrepancy S c (n_L + l - s + (j : ℤ) - (i : ℤ)) := fun i j ↦ by
    simp [M', combToeplitz_apply S c (l + 1) l (by omega), e_dim, show (i : ℕ) < l + 1 by omega]
  rw [← Matrix.det_submatrix_equiv_self e_dim M',
    det_upperRight (M'.submatrix e_dim e_dim) (discrepancy S c (n_L + m₀ + l))
      (fun i j ↦ by rw [htop1]; exact hd _ (by simp; omega) (by simp; omega))
      (fun i j hij ↦ by rw [htop1]; exact hd _ (by simp; omega) (by simp; omega))
      (fun i ↦ by rw [htop1]; congr 1; simp; omega), Nat.mul_comm (r + 1) (s + m₀)]
  set Q := (M'.submatrix e_dim e_dim).submatrix (Fin.natAdd (r + 1)) fun j : Fin (s + m₀) ↦
    ⟨j, by omega⟩
  have htop2 : ∀ (i : Fin s) (j : Fin (s + m₀)),
      Q (Fin.castAdd m₀ i) j = discrepancy S c (n_L - 1 + (j : ℤ) - (i : ℤ)) := fun i j ↦ by
    simp only [Q, Matrix.submatrix_apply, M', combToeplitz_apply S c (l + 1) l (by omega), e_dim,
      finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd,
      show r + 1 + (i : ℕ) < l + 1 by omega, ↓reduceIte]; congr 1; omega
  suffices hQ : Q.det = (discrepancy S c (n_L - 1)) ^ s * entry S ((m₀ : ℤ) - 1) (n_L - 1) by
    rw [hQ]; ring
  rw [det_diagBot Q (discrepancy S c (n_L - 1))
    (fun i j ↦ by rw [htop2]; exact hd _ (by simp; omega) (by simp; omega))
    (Or.inl fun i j hij ↦ by rw [htop2]; exact hd _ (by simp; omega) (by simp; omega))
    (fun i ↦ by rw [htop2]; simp)]
  congr 1; refine det_bot_toeplitz S (n_L - 1) m₀ fun i j ↦ ?_
  simp only [Q, Matrix.submatrix_apply, M', combToeplitz_apply S c (l + 1) l (by omega), e_dim,
    finCongr_apply, Fin.val_cast, Fin.val_natAdd,
    show ¬ (r + 1 + (s + (i : ℕ)) < l + 1) by omega, ↓reduceIte]; congr 1; omega

private theorem entry_pred_pow {K : Type*} [Field K] (S : ℤ → K)
    {m₀ : ℕ} {c : Fin (m₀ + 1) → K} (hc0 : c 0 = 1) {n_L n_R : ℤ}
    (hd : ∀ u : ℤ, n_L ≤ u → u ≤ n_R → discrepancy S c u = 0) (k : ℕ)
    (hk : n_L - 1 + k ≤ n_R - m₀ + 1) : entry S ((m₀ : ℤ) - 1) (n_L - 1 + k) =
      ((-1 : K) ^ m₀ * c (Fin.last m₀)) ^ k * entry S ((m₀ : ℤ) - 1) (n_L - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n_L - 1 + (k + 1 : ℕ) = (n_L - 1 + k) + 1 by omega,
      entry_pred_succ_eq_of_discrepancy S hc0 hd (by omega) (by omega), ih (by omega), pow_succ']
    ring

private theorem innerFrame_forms {K : Type*} [Field K] (S : ℤ → K)
    {m₀ : ℕ} {c : Fin (m₀ + 1) → K} (hc0 : c 0 = 1) {n₀ : ℤ} {l : ℕ}
    (hd : ∀ t : ℤ, n₀ ≤ t → t ≤ n₀ + m₀ + l - 1 → discrepancy S c t = 0) {i : ℕ} (hi : i ≤ l + 1) :
    innerTop S m₀ n₀ i = ((-1 : K) ^ m₀ * c (Fin.last m₀)) ^ i * innerTop S m₀ n₀ 0 ∧
      innerLeft S m₀ n₀ i = (discrepancy S c (n₀ - 1)) ^ i * innerTop S m₀ n₀ 0 ∧
      innerRight S m₀ n₀ l i =
        (-1 : K) ^ ((l + 1 - i) * m₀) * (discrepancy S c (n₀ + m₀ + l)) ^ (l + 1 - i) *
          (((-1 : K) ^ m₀ * c (Fin.last m₀)) ^ i * innerTop S m₀ n₀ 0) ∧
      innerBottom S m₀ n₀ l i =
        (-1 : K) ^ ((i + m₀) * (l + 1 - i)) * (discrepancy S c (n₀ - 1)) ^ i *
          (discrepancy S c (n₀ + m₀ + l)) ^ (l + 1 - i) * innerTop S m₀ n₀ 0 := by
  have hA : innerTop S m₀ n₀ i = ((-1 : K) ^ m₀ * c (Fin.last m₀)) ^ i * innerTop S m₀ n₀ 0 := by
    rw [innerTop_apply, entry_pred_pow S hc0 hd i (by omega), innerTop_apply]; simp
  have hB : innerLeft S m₀ n₀ i = (discrepancy S c (n₀ - 1)) ^ i * innerTop S m₀ n₀ 0 := by
    rcases i with _ | k <;> [simp; (rw [innerLeft_apply,
      show (m₀ : ℤ) - 1 + (k + 1 : ℕ) = ((m₀ + k : ℕ) : ℤ) by omega,
      entry_left_edge S hc0 hd (by omega), innerTop_apply]; simp)]
  have hC : innerRight S m₀ n₀ l i =
      (-1 : K) ^ ((l + 1 - i) * m₀) * (discrepancy S c (n₀ + m₀ + l)) ^ (l + 1 - i) *
        (((-1 : K) ^ m₀ * c (Fin.last m₀)) ^ i * innerTop S m₀ n₀ 0) := by
    rcases eq_or_lt_of_le hi with rfl | hlt
    · rw [innerRight_succ_eq_innerTop_succ, hA, Nat.sub_self]; simp
    · rw [innerRight_apply, show (m₀ : ℤ) + l - i = ((m₀ + (l - i) : ℕ) : ℤ) by omega,
        entry_right_edge S hc0 hd (k := l - i) (by omega),
        show n₀ + l - (l - i : ℕ) - 1 = n₀ - 1 + i by omega, ← innerTop_apply, hA,
        show l - i + 1 = l + 1 - i by omega]
  have hD : innerBottom S m₀ n₀ l i =
      (-1 : K) ^ ((i + m₀) * (l + 1 - i)) * (discrepancy S c (n₀ - 1)) ^ i *
        (discrepancy S c (n₀ + m₀ + l)) ^ (l + 1 - i) * innerTop S m₀ n₀ 0 := by
    rcases eq_or_lt_of_le hi with rfl | hlt
    · rw [innerBottom_succ_eq_innerLeft_succ, hB, Nat.sub_self]; simp
    · rw [innerBottom_apply, show (m₀ : ℤ) + l = ((m₀ + l : ℕ) : ℤ) by omega,
        entry_bottom_edge S hc0 hd (Nat.le_of_lt_succ hlt),
        show l - i + 1 = l + 1 - i by omega, innerTop_apply]; simp
  exact ⟨hA, hB, hC, hD⟩
end BlockHelpers

/-! ### 3. The Square Window Theorem and uniqueness of windows -/

section SquareWindowTheorem
variable {K : Type*} [Field K]

/-- **Square Window Theorem (Lunnon 2001).** Suppose `(m₀, n₀)` (`m₀ : ℕ`) is a topmost zero of
`S : ℤ → K` (`entry S m₀ n₀ = 0`, `entry S (m₀ - 1) n₀ ≠ 0`) with monic row-annihilating
recurrence `c : Fin (m₀ + 1) → K` (`c 0 = 1`), and `[n_L, n_R]` is a finite maximal vanishing
interval of `discrepancy S c` containing `[n₀, n₀ + m₀]`. Setting
`l := (n_R - n_L - m₀ + 1).toNat`, `[m₀, m₀ + l - 1] × [n_L, n_L + l - 1]` is a window
(`IsWindow S m₀ n_L l`) of side length `l ≥ 1` containing `(m₀, n₀)`. -/
theorem square_window_theorem (S : ℤ → K) {m₀ : ℕ} {n₀ n_L n_R : ℤ}
    (hne : entry S ((m₀ : ℤ) - 1) n₀ ≠ 0) {c : Fin (m₀ + 1) → K} (hc0 : c 0 = 1)
    (hnL : n_L ≤ n₀) (hnR : n₀ + m₀ ≤ n_R)
    (hd : ∀ t : ℤ, n_L ≤ t → t ≤ n_R → discrepancy S c t = 0)
    (hdL : discrepancy S c (n_L - 1) ≠ 0) (hdR : discrepancy S c (n_R + 1) ≠ 0) :
    let l : ℕ := (n_R - n_L - m₀ + 1).toNat
    1 ≤ l ∧ n_L ≤ n₀ ∧ n₀ < n_L + l ∧ IsWindow S m₀ n_L l := by
  intro l; have hl_pos : 1 ≤ l := by dsimp [l]; omega
  have hd' : ∀ t : ℤ, n_L ≤ t → t ≤ n_L + m₀ + l - 1 → discrepancy S c t = 0 :=
    fun t ht1 ht2 ↦ hd t ht1 (by dsimp [l] at ht2; omega)
  have hdR' : discrepancy S c (n_L + m₀ + l) ≠ 0 := by convert hdR using 2; dsimp [l]; omega
  have hP_ne : (-1 : K) ^ m₀ * c (Fin.last m₀) ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num))
    (last_ne_zero_of_monic_recurrence S m₀ n₀ hc0 (fun t h1 h2 ↦ hd t (by omega) (by omega)) hne)
  have hA0_ne : innerTop S m₀ n_L 0 ≠ 0 := fun h0 ↦ by
    rw [innerTop_apply, Nat.cast_zero, add_zero] at h0
    have hshift := entry_pred_pow S hc0 hd (n₀ - (n_L - 1)).toNat (by omega)
    rw [show n_L - 1 + (n₀ - (n_L - 1)).toNat = n₀ by omega, h0, mul_zero] at hshift
    exact hne hshift
  refine ⟨hl_pos, hnL, by dsimp [l]; omega,
    ⟨Nat.cast_nonneg m₀, hl_pos, fun i j hi hj ↦ ?_⟩, fun i hi ↦ ?_⟩
  · simpa [Nat.cast_add] using entry_eq_zero_of_range S hc0 hd' hi hj
  · obtain ⟨hA, hB, hC, hD⟩ := innerFrame_forms S hc0 hd' hi; rw [hA, hB, hC, hD]
    exact ⟨mul_ne_zero (pow_ne_zero _ hP_ne) hA0_ne, mul_ne_zero (pow_ne_zero _ hdL) hA0_ne,
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hdR'))
        (mul_ne_zero (pow_ne_zero _ hP_ne) hA0_ne),
      mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (pow_ne_zero _ hdL)) (pow_ne_zero _ hdR')) hA0_ne⟩

/-- Existential form of the Square Window Theorem at a topmost zero `(m₀, n₀)`: if the unique
monic annihilating recurrence discrepancy fails to vanish identically to the left of `n₀` and
to the right of `n₀ + m₀`, then `(m₀, n₀)` lies in the top row of an `IsWindow`. -/
theorem exists_isWindow_of_entry_eq_zero (S : ℤ → K) (m₀ : ℕ) (n₀ : ℤ)
    (hzero : entry S m₀ n₀ = 0) (hne : entry S ((m₀ : ℤ) - 1) n₀ ≠ 0)
    (hleft : ∀ c : Fin (m₀ + 1) → K, c 0 = 1 →
      (∀ t : ℤ, n₀ ≤ t → t ≤ n₀ + m₀ → discrepancy S c t = 0) → ∃ t₁ < n₀, discrepancy S c t₁ ≠ 0)
    (hright : ∀ c : Fin (m₀ + 1) → K, c 0 = 1 →
      (∀ t : ℤ, n₀ ≤ t → t ≤ n₀ + m₀ → discrepancy S c t = 0) →
      ∃ t₂ > n₀ + m₀, discrepancy S c t₂ ≠ 0) :
    ∃ n_L : ℤ, ∃ l : ℕ, n_L ≤ n₀ ∧ n₀ < n_L + l ∧ IsWindow S m₀ n_L l := by
  classical
  obtain ⟨c, ⟨hc0, hcd⟩, _⟩ := existsUnique_monic_recurrence S m₀ n₀ hzero hne
  obtain ⟨t₁, ht₁_lt, ht₁_ne⟩ := hleft c hc0 hcd; obtain ⟨t₂, ht₂_gt, ht₂_ne⟩ := hright c hc0 hcd
  have hexL : ∃ k : ℕ, discrepancy S c (n₀ - 1 - k) ≠ 0 :=
    ⟨(n₀ - 1 - t₁).toNat, by convert ht₁_ne using 2; omega⟩
  have hexR : ∃ k : ℕ, discrepancy S c (n₀ + m₀ + 1 + k) ≠ 0 :=
    ⟨(t₂ - (n₀ + m₀ + 1)).toNat, by convert ht₂_ne using 2; omega⟩
  set kL : ℕ := Nat.find hexL; set kR : ℕ := Nat.find hexR
  let n_L : ℤ := n₀ - kL; let n_R : ℤ := n₀ + m₀ + kR
  have hd_all : ∀ t : ℤ, n_L ≤ t → t ≤ n_R → discrepancy S c t = 0 := fun t ht1 ht2 ↦ by
    by_cases hlt : t < n₀
    · have hmin := not_not.mp (Nat.find_min hexL (m := (n₀ - 1 - t).toNat)
        (by have : n₀ - (kL : ℤ) ≤ t := ht1; omega))
      rwa [show n₀ - 1 - ((n₀ - 1 - t).toNat : ℤ) = t by omega] at hmin
    · by_cases hgt : n₀ + m₀ < t
      · have hmin := not_not.mp (Nat.find_min hexR (m := (t - (n₀ + m₀ + 1)).toNat)
          (by have : t ≤ n₀ + m₀ + (kR : ℤ) := ht2; omega))
        rwa [show n₀ + m₀ + 1 + ((t - (n₀ + m₀ + 1)).toNat : ℤ) = t by omega] at hmin
      · exact hcd t (by omega) (by omega)
  have hmain := square_window_theorem S hne hc0 (n_L := n_L) (n_R := n_R)
    (by dsimp [n_L]; omega) (by dsimp [n_R]; omega) hd_all
    (by convert Nat.find_spec hexL using 2; dsimp [n_L, kL]; omega)
    (by convert Nat.find_spec hexR using 2; dsimp [n_R, kR]; omega)
  exact ⟨n_L, (n_R - n_L - m₀ + 1).toNat, hmain.2.1, hmain.2.2.1, hmain.2.2.2⟩

/-- **Uniqueness of windows.** Over any commutative ring `R`, if two windows contain a common
cell `(m, n)`, then their top-left coordinates and side lengths coincide. -/
theorem IsWindow.eq_of_mem {R : Type*} [CommRing R] {S : ℤ → R}
    {m₁ n₁ m₂ n₂ : ℤ} {l₁ l₂ : ℕ} (hw₁ : IsWindow S m₁ n₁ l₁) (hw₂ : IsWindow S m₂ n₂ l₂)
    {m n : ℤ} (hm₁ : m₁ ≤ m ∧ m < m₁ + l₁) (hn₁ : n₁ ≤ n ∧ n < n₁ + l₁)
    (hm₂ : m₂ ≤ m ∧ m < m₂ + l₂) (hn₂ : n₂ ≤ n ∧ n < n₂ + l₂) :
    m₁ = m₂ ∧ n₁ = n₂ ∧ l₁ = l₂ := by
  have hm_lt : ∀ (a₁ b₁ a₂ b₂ : ℤ) (s₁ s₂ : ℕ), IsWindow S a₁ b₁ s₁ → IsWindow S a₂ b₂ s₂ →
      a₁ ≤ m ∧ m < a₁ + s₁ → b₁ ≤ n ∧ n < b₁ + s₁ →
      a₂ ≤ m ∧ m < a₂ + s₂ → b₂ ≤ n ∧ n < b₂ + s₂ → ¬ a₁ < a₂ :=
    fun a₁ b₁ a₂ b₂ s₁ s₂ w₁ w₂ ha₁ hb₁ ha₂ hb₂ hlt ↦ (w₂.2 (n - b₂ + 1).toNat (by omega)).1 <| by
      rw [innerTop_apply]
      convert w₁.1.2.2 (a₂ - 1 - a₁).toNat (n - b₁).toNat (by omega) (by omega) using 2 <;> omega
  obtain rfl : m₁ = m₂ := le_antisymm (not_lt.mp (hm_lt _ _ _ _ _ _ hw₂ hw₁ hm₂ hn₂ hm₁ hn₁))
    (not_lt.mp (hm_lt _ _ _ _ _ _ hw₁ hw₂ hm₁ hn₁ hm₂ hn₂))
  have hn_lt : ∀ (b₁ b₂ : ℤ) (s₁ s₂ : ℕ), IsWindow S m₁ b₁ s₁ → IsWindow S m₁ b₂ s₂ →
      m₁ ≤ m ∧ m < m₁ + s₁ → b₁ ≤ n ∧ n < b₁ + s₁ →
      m₁ ≤ m ∧ m < m₁ + s₂ → b₂ ≤ n ∧ n < b₂ + s₂ → ¬ b₁ < b₂ :=
    fun b₁ b₂ s₁ s₂ w₁ w₂ ha₁ hb₁ ha₂ hb₂ hlt ↦ (w₂.2 (m - m₁ + 1).toNat (by omega)).2.1 <| by
      rw [innerLeft_apply]
      convert w₁.1.2.2 (m - m₁).toNat (b₂ - 1 - b₁).toNat (by omega) (by omega) using 2 <;> omega
  obtain rfl : n₁ = n₂ := le_antisymm (not_lt.mp (hn_lt _ _ _ _ hw₂ hw₁ hm₂ hn₂ hm₁ hn₁))
    (not_lt.mp (hn_lt _ _ _ _ hw₁ hw₂ hm₁ hn₁ hm₂ hn₂))
  have hl_lt : ∀ (s₁ s₂ : ℕ), IsWindow S m₁ n₁ s₁ → IsWindow S m₁ n₁ s₂ → ¬ s₁ < s₂ :=
    fun s₁ s₂ w₁ w₂ hlt ↦ by
      have h := (w₁.2 s₁ (by omega)).2.2.2; have h0 := w₂.1.2.2 s₁ 0 hlt w₂.1.2.1
      rw [innerBottom_apply, add_sub_cancel_right] at h; rw [Nat.cast_zero, add_zero] at h0
      exact h h0
  exact ⟨rfl, rfl, le_antisymm (not_lt.mp (hl_lt _ _ hw₂ hw₁)) (not_lt.mp (hl_lt _ _ hw₁ hw₂))⟩

/-- Any two windows in a number wall either coincide or have disjoint interiors. -/
theorem IsWindow.disjoint_or_eq {R : Type*} [CommRing R] {S : ℤ → R}
    {m₁ n₁ m₂ n₂ : ℤ} {l₁ l₂ : ℕ} (hw₁ : IsWindow S m₁ n₁ l₁) (hw₂ : IsWindow S m₂ n₂ l₂) :
    (m₁ = m₂ ∧ n₁ = n₂ ∧ l₁ = l₂) ∨
      ∀ m n : ℤ, ¬ ((m₁ ≤ m ∧ m < m₁ + l₁ ∧ n₁ ≤ n ∧ n < n₁ + l₁) ∧
        (m₂ ≤ m ∧ m < m₂ + l₂ ∧ n₂ ≤ n ∧ n < n₂ + l₂)) := by
  classical
  by_cases hex : ∃ m n : ℤ, (m₁ ≤ m ∧ m < m₁ + l₁ ∧ n₁ ≤ n ∧ n < n₁ + l₁) ∧
      (m₂ ≤ m ∧ m < m₂ + l₂ ∧ n₂ ≤ n ∧ n < n₂ + l₂)
  · obtain ⟨m, n, ⟨hm₁, hm₁', hn₁, hn₁'⟩, ⟨hm₂, hm₂', hn₂, hn₂'⟩⟩ := hex
    exact Or.inl (hw₁.eq_of_mem hw₂ ⟨hm₁, hm₁'⟩ ⟨hn₁, hn₁'⟩ ⟨hm₂, hm₂'⟩ ⟨hn₂, hn₂'⟩)
  · exact Or.inr fun m n h ↦ hex ⟨m, n, h⟩

/-- **Bounded-Window Square Window Corollary.** If `S : ℤ → K` satisfies
`HasBoundedWindowsOn S nMin L`, then every zero entry `entry S m n = 0` with `0 ≤ m` and
`nMin + L ≤ n` belongs to a unique window `IsWindow S m₀ n₀ l`. -/
theorem exists_isWindow_of_entry_eq_zero_of_bounded (S : ℤ → K) {nMin : ℤ} {L : ℕ}
    (hb : HasBoundedWindowsOn S nMin L) {m n : ℤ} (hm : 0 ≤ m) (hn : nMin + L ≤ n)
    (hzero : entry S m n = 0) :
    ∃! p : ℤ × ℤ × ℕ,
      let (m₀, n₀, l) := p
      m₀ ≤ m ∧ m < m₀ + l ∧ n₀ ≤ n ∧ n < n₀ + l ∧ IsWindow S m₀ n₀ l := by
  classical
  lift m to ℕ using hm
  have hex_top : ∃ m₀ : ℕ, m₀ ≤ m ∧ ∀ r : ℕ, m₀ ≤ r → r ≤ m → entry S r n = 0 :=
    ⟨m, le_rfl, fun r hr1 hr2 ↦ by rw [show r = m by omega]; exact hzero⟩
  let m₀ := Nat.find hex_top; obtain ⟨hm₀_le, hm₀_run⟩ := Nat.find_spec hex_top
  have hm₀_pred_ne : entry S ((m₀ : ℤ) - 1) n ≠ 0 := by
    rcases eq_or_ne m₀ 0 with hm0 | hm0 <;> [simp [hm0]; skip]
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    intro hpred; rw [show ((m₀ : ℤ) - 1) = (m' : ℤ) by omega] at hpred
    exact Nat.find_min hex_top (by omega : m' < m₀) ⟨by omega, fun r hr1 hr2 ↦ by
      rcases eq_or_ne r m' with rfl | hr <;> [exact hpred; exact hm₀_run r (by omega) hr2]⟩
  obtain ⟨n_L, l, hnL_le, hn_lt, hw⟩ := exists_isWindow_of_entry_eq_zero S m₀ n
    (hm₀_run m₀ le_rfl hm₀_le) hm₀_pred_ne
    (fun c hc0 hcd ↦ by
      by_contra hall; push Not at hall
      exact absurd (hb m₀ (n - L) (L + 1) (Nat.cast_nonneg m₀) (by omega)
        ⟨Nat.cast_nonneg m₀, by omega, fun i j hi hj ↦ by
          simpa [Nat.cast_add] using entry_eq_zero_of_range S hc0
            (fun t ht1 ht2 ↦ if hlt : t < n then hall t hlt else hcd t (by omega) (by omega))
            hi hj⟩) (by omega))
    (fun c hc0 hcd ↦ by
      by_contra hall; push Not at hall
      exact absurd (hb m₀ n (L + 1) (Nat.cast_nonneg m₀) (by omega)
        ⟨Nat.cast_nonneg m₀, by omega, fun i j hi hj ↦ by
          simpa [Nat.cast_add] using entry_eq_zero_of_range S hc0
            (fun t ht1 ht2 ↦ if hgt : n + m₀ < t then hall t hgt else hcd t ht1 (by omega)) hi hj⟩)
        (by omega))
  have hm_lt : (m : ℤ) < (m₀ : ℤ) + l := by
    by_contra hge; exact (hw.2 (n_L + l - n).toNat (by omega)).2.2.2 (by
      rw [innerBottom_apply]
      convert hm₀_run (m₀ + l) (Nat.le_add_right m₀ l) (by omega) using 2 <;> [push_cast; skip] <;>
        omega)
  refine ⟨(m₀, n_L, l), ⟨by exact_mod_cast hm₀_le, hm_lt, hnL_le, hn_lt, hw⟩, ?_⟩
  rintro ⟨m₁, n₁, l₁⟩ ⟨hm₁a, hm₁b, hn₁a, hn₁b, hw₁⟩
  obtain ⟨rfl, rfl, rfl⟩ := hw₁.eq_of_mem hw ⟨hm₁a, hm₁b⟩ ⟨hn₁a, hn₁b⟩
    ⟨by exact_mod_cast hm₀_le, hm_lt⟩ ⟨hnL_le, hn_lt⟩; rfl
end SquareWindowTheorem

/-! ### 4. Inner Frame Geometric Ratio Law and Second Frame Constraint -/

section RatiosAndSecondFC
variable {K : Type*} [Field K]

private theorem entry_row0_laplace (S : ℤ → K) {m₀ : ℕ} {c : Fin (m₀ + 1) → K}
    (hc0 : c 0 = 1) (n : ℤ) :
    entry S m₀ n = (-1 : K) ^ m₀ * discrepancy S c (n + m₀) * entry S ((m₀ : ℤ) - 1) (n - 1) +
      ∑ j : Fin m₀, (-1 : K) ^ (j : ℕ) * discrepancy S c (n + j) *
        ((toeplitzSquare S n m₀).submatrix (0 : Fin (m₀ + 1)).succAbove
          (Fin.castSucc j).succAbove).det := by
  rw [show (m₀ : ℤ) = ((m₀ + 0 : ℕ) : ℤ) by simp, ← combToeplitz_det S hc0 1 0]
  set M' := combMat c 1 (m₀ + 0 + 1) * toeplitzSquare S n (m₀ + 0)
  let e_dim : Fin (m₀ + 1) ≃ Fin (m₀ + 0 + 1) := finCongr (by omega)
  rw [← Matrix.det_submatrix_equiv_self e_dim M', Matrix.det_succ_row_zero, Fin.sum_univ_castSucc]
  set N := M'.submatrix e_dim e_dim
  have hrow0 : ∀ j : Fin (m₀ + 1), N 0 j = discrepancy S c (n + j) := fun j ↦ by
    simp only [N, Matrix.submatrix_apply, M', combToeplitz_apply S c 1 0 (by omega), e_dim,
      finCongr_apply, Fin.val_cast, Fin.val_zero, Nat.zero_lt_one, ↓reduceIte, Nat.cast_zero,
      sub_zero]
  have hsub_row : ∀ j : Fin (m₀ + 1), N.submatrix Fin.succ j.succAbove =
      (toeplitzSquare S n m₀).submatrix (0 : Fin (m₀ + 1)).succAbove j.succAbove := fun j ↦ by
    ext r s; simp only [N, Matrix.submatrix_apply, Fin.zero_succAbove, M',
      combToeplitz_apply S c 1 0 (by omega), e_dim, finCongr_apply, Fin.val_cast, Fin.val_succ,
      show ¬ ((r : ℕ) + 1 < 1) by omega, ↓reduceIte, toeplitzSquare_apply]
  rw [show (-1 : K) ^ (Fin.last m₀ : ℕ) * N 0 (Fin.last m₀) *
      (N.submatrix Fin.succ (Fin.last m₀).succAbove).det =
      (-1 : K) ^ m₀ * discrepancy S c (n + m₀) * entry S ((m₀ : ℤ) - 1) (n - 1) by
    rw [hrow0, hsub_row, Fin.val_last]; congr 1
    refine det_bot_toeplitz S (n - 1) m₀ fun r s ↦ ?_
    simp only [Matrix.submatrix_apply, Fin.zero_succAbove, Fin.succAbove_last,
      toeplitzSquare_apply, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    congr 1; omega, add_comm]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ ↦ by rw [hrow0, hsub_row, Fin.val_castSucc])

private theorem recurrence_of_isWindow (S : ℤ → K) {m₀ : ℕ} {n₀ : ℤ} {l : ℕ}
    (hw : IsWindow S m₀ n₀ l) :
    ∃ c : Fin (m₀ + 1) → K, c 0 = 1 ∧ c (Fin.last m₀) ≠ 0 ∧
      (∀ t : ℤ, n₀ ≤ t → t ≤ n₀ + m₀ + l - 1 → discrepancy S c t = 0) ∧
      discrepancy S c (n₀ - 1) ≠ 0 ∧ discrepancy S c (n₀ + m₀ + l) ≠ 0 := by
  have hl : 1 ≤ l := hw.1.2.1
  have hzero0 : entry S m₀ n₀ = 0 := by simpa using hw.1.2.2 0 0 (by omega) (by omega)
  have hne0 : entry S ((m₀ : ℤ) - 1) n₀ ≠ 0 := by simpa [innerTop_apply] using (hw.2 1 (by omega)).1
  obtain ⟨c, ⟨hc0, hcd0⟩, _⟩ := existsUnique_monic_recurrence S m₀ n₀ hzero0 hne0
  have hd_step : ∀ s : ℕ, s < l →
      ∀ t : ℤ, n₀ ≤ t → t ≤ n₀ + m₀ + s → discrepancy S c t = 0 := by
    intro s hs; induction s with
    | zero => exact fun t ht1 ht2 ↦ hcd0 t ht1 (by omega)
    | succ s ih =>
      intro t ht1 ht2; by_cases hlt : t ≤ n₀ + m₀ + s <;> [exact ih (by omega) t ht1 hlt; skip]
      obtain rfl : t = (n₀ + (s + 1 : ℕ)) + m₀ := by omega
      have hentry0 : entry S m₀ (n₀ + (s + 1 : ℕ)) = 0 := by
        simpa using hw.1.2.2 0 (s + 1) (by omega) hs
      rw [entry_row0_laplace S hc0 (n₀ + (s + 1 : ℕ)), Finset.sum_eq_zero (fun j _ ↦ by
        rw [ih (by omega) _ (by omega) (by have := j.isLt; omega), mul_zero, zero_mul]),
        add_zero] at hentry0
      have htop_ne : entry S ((m₀ : ℤ) - 1) (n₀ + (s + 1 : ℕ) - 1) ≠ 0 := by
        have htop := (hw.2 (s + 1) (by omega)).1; rw [innerTop_apply] at htop
        convert htop using 2; omega
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hentry0).resolve_right htop_ne)).resolve_left
        (pow_ne_zero m₀ (by norm_num))
  have hd_all : ∀ t : ℤ, n₀ ≤ t → t ≤ n₀ + m₀ + l - 1 → discrepancy S c t = 0 :=
    fun t ht1 ht2 ↦ hd_step (l - 1) (by omega) t ht1 (by omega)
  refine ⟨c, hc0, last_ne_zero_of_monic_recurrence S m₀ n₀ hc0 hcd0 hne0, hd_all,
    fun h0 ↦ (hw.2 1 (by omega)).2.1 ?_, fun h0 ↦ (hw.2 l (by omega)).2.2.1 ?_⟩
  · rw [innerLeft_apply, show (m₀ : ℤ) - 1 + (1 : ℕ) = ((m₀ + 0 : ℕ) : ℤ) by omega,
      entry_left_edge S hc0 hd_all (Nat.zero_le l), h0, pow_one, zero_mul]
  · rw [innerRight_apply, show (m₀ : ℤ) + l - l = ((m₀ + 0 : ℕ) : ℤ) by omega,
      entry_right_edge S hc0 hd_all (Nat.zero_le l), h0, pow_one, mul_zero, zero_mul]

private theorem neg_one_pow_eq {a b : ℕ}
    (h : ∃ t : ℕ, a + b = 2 * t) : (-1 : K) ^ a = (-1 : K) ^ b := by
  obtain ⟨t, ht⟩ := h; apply mul_right_cancel₀ (pow_ne_zero b (by norm_num : (-1 : K) ≠ 0))
  rw [← pow_add, ht, pow_mul (-1 : K) 2 t, neg_one_sq, one_pow,
    ← pow_add, ← two_mul, pow_mul (-1 : K) 2 b, neg_one_sq, one_pow]

private theorem innerFrame_ratios (S : ℤ → K) {m₀ : ℕ} {n₀ : ℤ} {l : ℕ}
    (hw : IsWindow S m₀ n₀ l) {c : Fin (m₀ + 1) → K} (hc0 : c 0 = 1)
    (hd : ∀ t : ℤ, n₀ ≤ t → t ≤ n₀ + m₀ + l - 1 → discrepancy S c t = 0)
    (hdR : discrepancy S c (n₀ + m₀ + l) ≠ 0) :
    let p := (-1 : K) ^ m₀ * c (Fin.last m₀); let α := discrepancy S c (n₀ - 1)
    let β := discrepancy S c (n₀ + m₀ + l)
    let r_val := (-1 : K) ^ m₀ * p / β; let s_val := (-1 : K) ^ (l + m₀) * α / β
    (∀ i : ℕ, i ≤ l →
      innerTop S m₀ n₀ (i + 1) = p * innerTop S m₀ n₀ i ∧
      innerLeft S m₀ n₀ (i + 1) = α * innerLeft S m₀ n₀ i ∧
      innerRight S m₀ n₀ l (i + 1) = r_val * innerRight S m₀ n₀ l i ∧
      innerBottom S m₀ n₀ l (i + 1) = s_val * innerBottom S m₀ n₀ l i) ∧
    innerTop S m₀ n₀ 1 / innerTop S m₀ n₀ 0 = p ∧ innerLeft S m₀ n₀ 1 / innerLeft S m₀ n₀ 0 = α ∧
    innerRight S m₀ n₀ l 1 / innerRight S m₀ n₀ l 0 = r_val ∧
    innerBottom S m₀ n₀ l 1 / innerBottom S m₀ n₀ l 0 = s_val := by
  intro p α β r_val s_val
  have hstep : ∀ i : ℕ, i ≤ l →
      innerTop S m₀ n₀ (i + 1) = p * innerTop S m₀ n₀ i ∧
      innerLeft S m₀ n₀ (i + 1) = α * innerLeft S m₀ n₀ i ∧
      innerRight S m₀ n₀ l (i + 1) = r_val * innerRight S m₀ n₀ l i ∧
      innerBottom S m₀ n₀ l (i + 1) = s_val * innerBottom S m₀ n₀ l i := fun i hi ↦ by
    obtain ⟨hAi, hBi, hCi, hDi⟩ := innerFrame_forms S hc0 hd (Nat.le_succ_of_le hi)
    obtain ⟨hAs, hBs, hCs, hDs⟩ := innerFrame_forms S hc0 hd (Nat.succ_le_succ hi)
    change _ = p ^ i * _ at hAi; change _ = p ^ (i + 1) * _ at hAs
    change _ = α ^ i * _ at hBi; change _ = α ^ (i + 1) * _ at hBs
    change _ = (-1 : K) ^ ((l + 1 - i) * m₀) * β ^ (l + 1 - i) * (p ^ i * _) at hCi
    change _ = (-1 : K) ^ ((l + 1 - (i + 1)) * m₀) * β ^ (l + 1 - (i + 1)) *
      (p ^ (i + 1) * _) at hCs
    change _ = (-1 : K) ^ ((i + m₀) * (l + 1 - i)) * α ^ i * β ^ (l + 1 - i) * _ at hDi
    change _ = (-1 : K) ^ ((i + 1 + m₀) * (l + 1 - (i + 1))) * α ^ (i + 1) *
      β ^ (l + 1 - (i + 1)) * _ at hDs
    refine ⟨by rw [hAs, hAi, pow_succ']; ring, by rw [hBs, hBi, pow_succ']; ring, ?_, ?_⟩
    · set q := l - i
      rw [hCs, hCi, show l + 1 - i = q + 1 by dsimp [q]; omega,
        show l + 1 - (i + 1) = q by dsimp [q]; omega,
        pow_succ' β q, pow_succ' p i, eq_comm, div_mul_eq_mul_div, div_eq_iff hdR]
      have hsgn : (-1 : K) ^ m₀ * (-1 : K) ^ ((q + 1) * m₀) = (-1 : K) ^ (q * m₀) := by
        rw [← pow_add]; exact neg_one_pow_eq ⟨m₀ + q * m₀, by ring⟩
      linear_combination (β ^ q * (p * p ^ i * innerTop S m₀ n₀ 0) * β) * hsgn
    · set q := l - i
      rw [hDs, hDi, show l + 1 - i = q + 1 by dsimp [q]; omega,
        show l + 1 - (i + 1) = q by dsimp [q]; omega,
        pow_succ' β q, pow_succ' α i, eq_comm, div_mul_eq_mul_div, div_eq_iff hdR]
      have hsgn : (-1 : K) ^ (l + m₀) * (-1 : K) ^ ((i + m₀) * (q + 1)) =
          (-1 : K) ^ ((i + 1 + m₀) * q) := by
        rw [← pow_add]; refine neg_one_pow_eq ⟨(i + m₀) + (i + 1 + m₀) * q, ?_⟩
        rw [show l = q + i by dsimp [q]; omega]; ring
      linear_combination ((α * α ^ i) * β ^ q * innerTop S m₀ n₀ 0 * β) * hsgn
  obtain ⟨hA0, hB0, hC0, hD0⟩ := hstep 0 (Nat.zero_le l)
  exact ⟨hstep, by rw [hA0, mul_div_cancel_right₀ _ (hw.2 0 (by omega)).1],
    by rw [hB0, mul_div_cancel_right₀ _ (hw.2 0 (by omega)).2.1],
    by rw [hC0, mul_div_cancel_right₀ _ (hw.2 0 (by omega)).2.2.1],
    by rw [hD0, mul_div_cancel_right₀ _ (hw.2 0 (by omega)).2.2.2]⟩

/-- **Inner Frame Geometric Ratio Theorem (Lunnon 2001).** For every window
`IsWindow S m₀ n₀ l` over a field `K`, the four edges of the inner frame form geometric
progressions with explicit nonzero ratios `P = A₁ / A₀`, `Q = B₁ / B₀`, `R = C₁ / C₀`, and
`S_ratio = D₁ / D₀` satisfying `P * S_ratio = (-1 : K) ^ l * (Q * R)` and
`P * S_ratio / (Q * R) = (-1 : K) ^ l`. -/
theorem innerFrame_geometric_and_ratio_law (S : ℤ → K) {m₀ n₀ : ℤ} {l : ℕ}
    (hw : IsWindow S m₀ n₀ l) :
    let P : K := innerTop S m₀ n₀ 1 / innerTop S m₀ n₀ 0
    let Q : K := innerLeft S m₀ n₀ 1 / innerLeft S m₀ n₀ 0
    let R : K := innerRight S m₀ n₀ l 1 / innerRight S m₀ n₀ l 0
    let S_ratio : K := innerBottom S m₀ n₀ l 1 / innerBottom S m₀ n₀ l 0
    P ≠ 0 ∧ Q ≠ 0 ∧ R ≠ 0 ∧ S_ratio ≠ 0 ∧
      (∀ i : ℕ, i ≤ l → innerTop S m₀ n₀ (i + 1) = P * innerTop S m₀ n₀ i) ∧
      (∀ i : ℕ, i ≤ l → innerLeft S m₀ n₀ (i + 1) = Q * innerLeft S m₀ n₀ i) ∧
      (∀ i : ℕ, i ≤ l → innerRight S m₀ n₀ l (i + 1) = R * innerRight S m₀ n₀ l i) ∧
      (∀ i : ℕ, i ≤ l → innerBottom S m₀ n₀ l (i + 1) = S_ratio * innerBottom S m₀ n₀ l i) ∧
      P * S_ratio = (-1 : K) ^ l * (Q * R) ∧ P * S_ratio / (Q * R) = (-1 : K) ^ l := by
  have hm₀ : 0 ≤ m₀ := hw.1.1; lift m₀ to ℕ using hm₀
  obtain ⟨c, hc0, hclast, hd, hdL, hdR⟩ := recurrence_of_isWindow S hw
  obtain ⟨hstep, hP, hQ, hR, hS⟩ := innerFrame_ratios S hw hc0 hd hdR
  dsimp only; rw [hP, hQ, hR, hS]
  have hp_ne : (-1 : K) ^ m₀ * c (Fin.last m₀) ≠ 0 :=
    mul_ne_zero (pow_ne_zero m₀ (by norm_num : (-1 : K) ≠ 0)) hclast
  have hr_ne := div_ne_zero (mul_ne_zero (pow_ne_zero m₀ (by norm_num : (-1 : K) ≠ 0)) hp_ne) hdR
  have hs_ne :=
    div_ne_zero (mul_ne_zero (pow_ne_zero (l + m₀) (by norm_num : (-1 : K) ≠ 0)) hdL) hdR
  have hlaw : ((-1 : K) ^ m₀ * c (Fin.last m₀)) *
      ((-1 : K) ^ (l + m₀) * discrepancy S c (n₀ - 1) / discrepancy S c (n₀ + m₀ + l)) =
      (-1 : K) ^ l * (discrepancy S c (n₀ - 1) *
        ((-1 : K) ^ m₀ * ((-1 : K) ^ m₀ * c (Fin.last m₀)) / discrepancy S c (n₀ + m₀ + l))) := by
    rw [pow_add]; ring
  exact ⟨hp_ne, hdL, hr_ne, hs_ne, fun i hi ↦ (hstep i hi).1, fun i hi ↦ (hstep i hi).2.1,
    fun i hi ↦ (hstep i hi).2.2.1, fun i hi ↦ (hstep i hi).2.2.2, hlaw,
    div_eq_of_eq_mul (mul_ne_zero hdL hr_ne) hlaw⟩

/-- Existential formulation of the Inner Frame Geometric Ratio Theorem
. -/
theorem exists_innerFrame_ratios (S : ℤ → K) {m₀ n₀ : ℤ} {l : ℕ} (hw : IsWindow S m₀ n₀ l) :
    ∃ P Q R S_ratio : K, P ≠ 0 ∧ Q ≠ 0 ∧ R ≠ 0 ∧ S_ratio ≠ 0 ∧
      (∀ i : ℕ, i ≤ l → innerTop S m₀ n₀ (i + 1) = P * innerTop S m₀ n₀ i) ∧
      (∀ i : ℕ, i ≤ l → innerLeft S m₀ n₀ (i + 1) = Q * innerLeft S m₀ n₀ i) ∧
      (∀ i : ℕ, i ≤ l → innerRight S m₀ n₀ l (i + 1) = R * innerRight S m₀ n₀ l i) ∧
      (∀ i : ℕ, i ≤ l → innerBottom S m₀ n₀ l (i + 1) = S_ratio * innerBottom S m₀ n₀ l i) ∧
      P * S_ratio / (Q * R) = (-1 : K) ^ l := by
  have h := innerFrame_geometric_and_ratio_law S hw
  exact ⟨_, _, _, _, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

/-- **Second Frame Constraint (Lunnon 2001).** For every window `IsWindow S m₀ n₀ l` over a field
`K` and every `k ≤ l + 1`, the bottom inner-frame entry satisfies
`D_k = (-1) ^ (l * k) * B_k * C_k / A_k`. -/
theorem secondFrameConstraint (S : ℤ → K) {m₀ n₀ : ℤ} {l k : ℕ}
    (hw : IsWindow S m₀ n₀ l) (hk : k ≤ l + 1) :
    innerBottom S m₀ n₀ l k =
      (-1 : K) ^ (l * k) * innerLeft S m₀ n₀ k * innerRight S m₀ n₀ l k / innerTop S m₀ n₀ k := by
  rcases innerFrame_geometric_and_ratio_law S hw with ⟨_, _, _, _, hA, hB, hC, hD, hlaw, _⟩
  set P := innerTop S m₀ n₀ 1 / innerTop S m₀ n₀ 0
  set Q := innerLeft S m₀ n₀ 1 / innerLeft S m₀ n₀ 0
  set R := innerRight S m₀ n₀ l 1 / innerRight S m₀ n₀ l 0
  set S_ratio := innerBottom S m₀ n₀ l 1 / innerBottom S m₀ n₀ l 0
  have hpow : ∀ j : ℕ, j ≤ l + 1 → innerTop S m₀ n₀ j = P ^ j * innerTop S m₀ n₀ 0 ∧
      innerLeft S m₀ n₀ j = Q ^ j * innerLeft S m₀ n₀ 0 ∧
      innerRight S m₀ n₀ l j = R ^ j * innerRight S m₀ n₀ l 0 ∧
      innerBottom S m₀ n₀ l j = S_ratio ^ j * innerBottom S m₀ n₀ l 0 := fun j hj ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨ihA, ihB, ihC, ihD⟩ := ih (by omega)
      rw [hA j (by omega), ihA, hB j (by omega), ihB, hC j (by omega), ihC, hD j (by omega), ihD]
      simp [pow_succ', mul_assoc]
  obtain ⟨hkA, hkB, hkC, hkD⟩ := hpow k hk
  rw [eq_div_iff (hw.2 k hk).1, hkA, hkB, hkC, hkD, innerLeft_zero_eq_innerTop_zero,
    innerBottom_zero_eq_innerRight_zero]
  have hpow_law : (P * S_ratio) ^ k = (-1 : K) ^ (l * k) * Q ^ k * R ^ k := by
    rw [hlaw, mul_pow, mul_pow, ← pow_mul]; ring
  rw [show S_ratio ^ k * innerRight S m₀ n₀ l 0 * (P ^ k * innerTop S m₀ n₀ 0) =
    (P * S_ratio) ^ k * innerTop S m₀ n₀ 0 * innerRight S m₀ n₀ l 0 by rw [mul_pow]; ring, hpow_law]
  ring
end RatiosAndSecondFC

/-! ### 5. The Third Frame Constraint -/

section ThirdFrameConstraint
variable {K : Type*} [Field K]

private theorem det_row_single {N : ℕ} (M : Matrix (Fin (N + 1)) (Fin (N + 1)) K)
    (piv col : Fin (N + 1)) (h0 : ∀ j : Fin (N + 1), j ≠ col → M piv j = 0) :
    M.det = (-1 : K) ^ ((piv : ℕ) + (col : ℕ)) * M piv col *
      (M.submatrix piv.succAbove col.succAbove).det := by
  rw [Matrix.det_succ_row M piv]
  exact Finset.sum_eq_single col (fun j _ hj ↦ by rw [h0 j hj, mul_zero, zero_mul])
    fun h ↦ absurd (Finset.mem_univ _) h

private theorem det_row_pair {N : ℕ} (M : Matrix (Fin (N + 1)) (Fin (N + 1)) K)
    (piv c₁ c₂ : Fin (N + 1)) (hne : c₁ ≠ c₂)
    (h0 : ∀ j : Fin (N + 1), j ≠ c₁ → j ≠ c₂ → M piv j = 0) :
    M.det = (-1 : K) ^ ((piv : ℕ) + (c₁ : ℕ)) * M piv c₁ *
        (M.submatrix piv.succAbove c₁.succAbove).det +
      (-1 : K) ^ ((piv : ℕ) + (c₂ : ℕ)) * M piv c₂ *
        (M.submatrix piv.succAbove c₂.succAbove).det := by
  rw [Matrix.det_succ_row M piv, ← Finset.add_sum_erase _ _ (Finset.mem_univ c₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ c₂⟩),
    Finset.sum_eq_zero (fun j hj ↦ by
      rw [h0 j (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Finset.mem_erase.mp hj).1,
        mul_zero, zero_mul]), add_zero]

private def auxMat (S : ℤ → K) {m₀ : ℕ} (c : Fin (m₀ + 1) → K)
    (n₀ : ℤ) (l r : ℕ) (n : ℤ) : Matrix (Fin ((r + 1) + m₀)) (Fin ((r + 1) + m₀)) K :=
  Matrix.of fun i j ↦ if (i : ℕ) < r + 1 then discrepancy S c (n₀ + l + 1 + (j : ℤ) - (i : ℤ))
    else S (n + (j : ℤ) - (((i : ℕ) - (r + 1) : ℕ) : ℤ))

private theorem auxMat_bot (S : ℤ → K) {m₀ : ℕ} (c : Fin (m₀ + 1) → K)
    (n₀ : ℤ) (l r : ℕ) (n : ℤ) (u : Fin m₀) (j : Fin ((r + 1) + m₀)) :
    auxMat S c n₀ l r n (Fin.natAdd (r + 1) u) j = S (n + (j : ℤ) - (u : ℤ)) := by
  simp only [auxMat, Matrix.of_apply, Fin.val_natAdd, Nat.not_lt.mpr (Nat.le_add_right (r + 1) u),
    ↓reduceIte, Nat.add_sub_cancel_left]

private theorem outerRight_eq_auxMat (S : ℤ → K) {m₀ : ℕ} {c : Fin (m₀ + 1) → K}
    (hc0 : c 0 = 1) (n₀ : ℤ) {l k : ℕ} (hk : k ≤ l) :
    outerRight S m₀ n₀ l k = (auxMat S c n₀ l (l - k) (n₀ + k)).det := by
  rw [outerRight_apply, show (m₀ : ℤ) + l - k = ((m₀ + (l - k) : ℕ) : ℤ) by omega,
    ← combToeplitz_det S hc0 (l - k + 1) (l - k) (n₀ + l + 1)]
  let e_dim : Fin ((l - k + 1) + m₀) ≃ Fin (m₀ + (l - k) + 1) := finCongr (by omega)
  rw [← Matrix.det_submatrix_equiv_self e_dim]; congr 1; ext i j
  simp only [Matrix.submatrix_apply, auxMat, Matrix.of_apply,
    combToeplitz_apply S c (l - k + 1) (l - k) (by omega), e_dim, finCongr_apply, Fin.val_cast]
  split_ifs with h <;> [rfl; (congr 1; omega)]

private def tierMat (S : ℤ → K) {m₀ : ℕ} (c : Fin (m₀ + 1) → K) (n₀ : ℤ) (r k : ℕ) :
    Matrix (Fin ((r + 1) + (k + m₀))) (Fin ((r + 1) + (k + m₀))) K :=
  Matrix.of fun u v ↦
    if (u : ℕ) < r + 1 then discrepancy S c (n₀ + r + 1 + (v : ℤ) - (u : ℤ))
    else if (u : ℕ) < r + 1 + k then discrepancy S c (n₀ + r + (v : ℤ) - (u : ℤ))
    else S (n₀ + r + (v : ℤ) - (u : ℤ))

private theorem det_tierMat (S : ℤ → K) {m₀ : ℕ} {c : Fin (m₀ + 1) → K}
    {n₀ : ℤ} {l r k : ℕ} (hl_rk : l = r + k)
    (hd : ∀ t : ℤ, n₀ ≤ t → t ≤ n₀ + m₀ + l - 1 → discrepancy S c t = 0) :
    (tierMat S c n₀ r k).det = (-1 : K) ^ (k * (r + 1)) * (discrepancy S c (n₀ - 1)) ^ k *
      (auxMat S c n₀ l r (n₀ - 1)).det := by
  let e_comm : Fin ((k + m₀) + (r + 1)) ≃ Fin ((r + 1) + (k + m₀)) := finCongr (Nat.add_comm _ _)
  let e_re : Fin (k + (m₀ + (r + 1))) ≃ Fin ((k + m₀) + (r + 1)) := finCongr (by omega)
  set sub1_blk := (((tierMat S c n₀ r k).submatrix e_comm e_comm).submatrix
    (blockSwap (k + m₀) (r + 1)) id).submatrix e_re e_re
  have htop_b : ∀ (i : Fin k) (j : Fin (k + (m₀ + (r + 1)))),
      sub1_blk (Fin.castAdd (m₀ + (r + 1)) i) j =
        discrepancy S c (n₀ - 1 + (j : ℤ) - (i : ℤ)) := fun i j ↦ by
    have hbs := blockSwap_val_lt (a := k + m₀) (b := r + 1)
      (i := e_re (Fin.castAdd (m₀ + (r + 1)) i)) (by simp [e_re]; omega)
    simp only [sub1_blk, Matrix.submatrix_apply, id_eq, tierMat, Matrix.of_apply, e_comm, e_re,
      finCongr_apply, Fin.val_cast]
    simp only [e_re, finCongr_apply, Fin.val_cast, Fin.val_castAdd] at hbs
    simp only [hbs, show ¬ (r + 1 + (i : ℕ) < r + 1) by omega,
      show r + 1 + (i : ℕ) < r + 1 + k by omega, ↓reduceIte]; congr 1; omega
  have hblk_eval : sub1_blk.det = (discrepancy S c (n₀ - 1)) ^ k *
      ((-1 : K) ^ (m₀ * (r + 1)) * (auxMat S c n₀ l r (n₀ - 1)).det) := by
    rw [det_diagBot sub1_blk (discrepancy S c (n₀ - 1))
      (fun i j ↦ by rw [htop_b]; exact hd _ (by simp; omega) (by simp; omega))
      (Or.inl fun i j hij ↦ by rw [htop_b]; exact hd _ (by simp; omega) (by simp; omega))
      (fun i ↦ by rw [htop_b]; simp)]
    congr 1; set rem := sub1_blk.submatrix (Fin.natAdd k) (Fin.natAdd k)
    let e_mcomm : Fin ((r + 1) + m₀) ≃ Fin (m₀ + (r + 1)) := finCongr (Nat.add_comm _ _)
    have hrem_eq : (rem.submatrix e_mcomm e_mcomm).submatrix (blockSwap (r + 1) m₀) id =
        auxMat S c n₀ l r (n₀ - 1) := by
      ext u v
      have hv_val : (e_re (Fin.natAdd k (e_mcomm v)) : ℕ) = k + (v : ℕ) := by simp [e_re, e_mcomm]
      simp only [rem, sub1_blk, Matrix.submatrix_apply, id_eq, tierMat, auxMat, Matrix.of_apply]
      by_cases hu_r : (u : ℕ) < r + 1
      · have hbs1 := blockSwap_val_lt (b := m₀) hu_r
        have hbs2 : (blockSwap (k + m₀) (r + 1)
            (e_re (Fin.natAdd k (e_mcomm (blockSwap (r + 1) m₀ u)))) : ℕ) = (u : ℕ) := by
          rw [blockSwap_val_ge (by simp [e_re, e_mcomm, hbs1])]; simp [e_re, e_mcomm, hbs1]; omega
        simp only [hu_r, ↓reduceIte, e_comm, finCongr_apply, Fin.val_cast, hbs2, hv_val]
        congr 1; omega
      · have hbs1 := blockSwap_val_ge (a := r + 1) (b := m₀) (not_lt.mp hu_r)
        have hbs2 : (blockSwap (k + m₀) (r + 1)
            (e_re (Fin.natAdd k (e_mcomm (blockSwap (r + 1) m₀ u)))) : ℕ) =
            r + 1 + (k + ((u : ℕ) - (r + 1))) := by
          rw [blockSwap_val_lt (by simp [e_re, e_mcomm, hbs1]; have := u.isLt; omega)]
          simp [e_re, e_mcomm, hbs1]
        simp only [hu_r, show ¬ (r + 1 + (k + ((u : ℕ) - (r + 1))) < r + 1) by omega,
          show ¬ (r + 1 + (k + ((u : ℕ) - (r + 1))) < r + 1 + k) by omega,
          ↓reduceIte, e_comm, finCongr_apply, Fin.val_cast, hbs2, hv_val]; congr 1; omega
    rw [← Matrix.det_submatrix_equiv_self e_mcomm rem, det_blockSwap_rows, hrem_eq, Nat.mul_comm]
  rw [← Matrix.det_submatrix_equiv_self e_comm (tierMat S c n₀ r k), det_blockSwap_rows,
    ← Matrix.det_submatrix_equiv_self e_re, hblk_eval]
  have hsgn : (-1 : K) ^ ((k + m₀) * (r + 1)) * (-1 : K) ^ (m₀ * (r + 1)) =
      (-1 : K) ^ (k * (r + 1)) := by
    rw [← pow_add]; exact neg_one_pow_eq ⟨(k + m₀) * (r + 1), by ring⟩
  linear_combination ((discrepancy S c (n₀ - 1)) ^ k * (auxMat S c n₀ l r (n₀ - 1)).det) * hsgn

private theorem outerBottom_split (S : ℤ → K) {m₀ : ℕ} {c : Fin (m₀ + 1) → K}
    (hc0 : c 0 = 1) {n₀ : ℤ} {l k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ l)
    (hd : ∀ t : ℤ, n₀ ≤ t → t ≤ n₀ + m₀ + l - 1 → discrepancy S c t = 0) :
    let r := l - k
    outerBottom S m₀ n₀ l k =
      (-1 : K) ^ ((r + 1) + k * (r + 1)) * (discrepancy S c (n₀ - 1)) ^ (k + 1) *
        (auxMat S c n₀ l r (n₀ - 1)).det +
      (-1 : K) ^ ((r + 1) + (m₀ + l + 1) + (r + 1) * (k + m₀)) *
        (discrepancy S c (n₀ + m₀ + l)) ^ (r + 2) * outerLeft S m₀ n₀ k := by
  intro r; have hl_rk : l = r + k := by dsimp [r]; omega
  rw [outerBottom_apply, show (m₀ : ℤ) + l + 1 = ((m₀ + (l + 1) : ℕ) : ℤ) by omega,
    show n₀ + l - k = n₀ + r by omega, ← combToeplitz_det S hc0 (l + 2) (l + 1)]
  set M' := combMat c (l + 2) (m₀ + (l + 1) + 1) * toeplitzSquare S (n₀ + r) (m₀ + (l + 1))
  let piv : Fin (m₀ + (l + 1) + 1) := ⟨r + 1, by omega⟩
  have hpiv : ∀ j : Fin (m₀ + (l + 1) + 1), M' piv j = discrepancy S c (n₀ - 1 + (j : ℤ)) :=
    fun j ↦ by
      simp only [M', combToeplitz_apply S c (l + 2) (l + 1) (by omega), piv,
        show r + 1 < l + 2 by omega, ↓reduceIte]; congr 1; omega
  rw [det_row_pair M' piv 0 (Fin.last (m₀ + (l + 1))) (Fin.ne_of_val_ne (by simp))
    (fun j hj0 hjL ↦ by
      have : 0 < (j : ℕ) := Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h)
      have : (j : ℕ) < m₀ + (l + 1) :=
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) fun h ↦ hjL (Fin.ext h)
      rw [hpiv]; exact hd _ (by omega) (by omega)),
    hpiv 0, hpiv (Fin.last _)]
  simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_last]
  rw [show n₀ - 1 + ((m₀ + (l + 1) : ℕ) : ℤ) = n₀ + m₀ + l by omega]
  let e_dim : Fin ((r + 1) + (k + m₀)) ≃ Fin (m₀ + (l + 1)) := finCongr (by omega)
  congr 1
  · have hsub1_eq : (M'.submatrix piv.succAbove (0 : Fin (m₀ + (l + 1) + 1)).succAbove).submatrix
        e_dim e_dim = tierMat S c n₀ r k := by
      ext u v; simp only [Matrix.submatrix_apply, Fin.zero_succAbove, tierMat, Matrix.of_apply]
      by_cases hu : (u : ℕ) < r + 1
      · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp [e_dim, piv, hu]))]
        simp only [hu, ↓reduceIte, M', combToeplitz_apply S c (l + 2) (l + 1) (by omega),
          Fin.val_castSucc, Fin.val_succ, e_dim, finCongr_apply, Fin.val_cast,
          show (u : ℕ) < l + 2 by omega]; congr 1; omega
      · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp [e_dim, piv]; omega))]
        simp only [hu, ↓reduceIte, M', combToeplitz_apply S c (l + 2) (l + 1) (by omega),
          Fin.val_succ, e_dim, finCongr_apply, Fin.val_cast]
        by_cases hu2 : (u : ℕ) < r + 1 + k <;>
          [simp only [hu2, show (u : ℕ) + 1 < l + 2 by omega, ↓reduceIte];
           simp only [hu2, show ¬ ((u : ℕ) + 1 < l + 2) by omega, ↓reduceIte]] <;> (congr 1; omega)
    rw [← Matrix.det_submatrix_equiv_self e_dim, hsub1_eq, det_tierMat S hl_rk hd]
    change (-1 : K) ^ (r + 1) * discrepancy S c (n₀ - 1) * _ = _
    rw [pow_add (-1 : K) (r + 1) (k * (r + 1)), pow_succ' (discrepancy S c (n₀ - 1)) k]; ring
  · set sub2 := (M'.submatrix piv.succAbove (Fin.last (m₀ + (l + 1))).succAbove).submatrix
      e_dim e_dim
    have htop2 : ∀ (i : Fin (r + 1)) (j : Fin ((r + 1) + (k + m₀))),
        sub2 (Fin.castAdd (k + m₀) i) j =
          discrepancy S c (n₀ + r + (j : ℤ) - (i : ℤ)) := fun i j ↦ by
      simp only [sub2, Matrix.submatrix_apply, Fin.succAbove_last]
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp [e_dim, piv, i.isLt]))]
      simp [M', combToeplitz_apply S c (l + 2) (l + 1) (by omega), e_dim,
        show (i : ℕ) < l + 2 by omega]
    rw [← Matrix.det_submatrix_equiv_self e_dim,
      show sub2.det = (-1 : K) ^ ((r + 1) * (k + m₀)) *
          (discrepancy S c (n₀ + m₀ + l)) ^ (r + 1) * outerLeft S m₀ n₀ k by
        rw [det_upperRight sub2 (discrepancy S c (n₀ + m₀ + l))
          (fun i j ↦ by rw [htop2]; exact hd _ (by simp; omega) (by simp; omega))
          (fun i j hij ↦ by rw [htop2]; exact hd _ (by simp; omega) (by simp; omega))
          (fun i ↦ by rw [htop2]; congr 1; simp; omega)]
        congr 1; rw [outerLeft_apply, show (m₀ : ℤ) - 1 + k = ((m₀ + (k - 1) : ℕ) : ℤ) by omega,
          ← combToeplitz_det S hc0 k (k - 1) (n₀ - 2)]
        let e_k : Fin (k + m₀) ≃ Fin (m₀ + (k - 1) + 1) := finCongr (by omega)
        rw [← Matrix.det_submatrix_equiv_self e_k]; congr 1; ext u v
        simp only [sub2, Matrix.submatrix_apply, Fin.succAbove_last, e_k, finCongr_apply]
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp [e_dim, piv]))]
        simp only [M', combToeplitz_apply S c (l + 2) (l + 1) (by omega),
          combToeplitz_apply S c k (k - 1) (by omega), Fin.val_succ, Fin.val_castSucc, e_dim,
          finCongr_apply, Fin.val_cast, Fin.val_natAdd]
        by_cases hu : (u : ℕ) < k <;>
          [simp only [hu, show r + 1 + (u : ℕ) + 1 < l + 2 by omega, ↓reduceIte];
           simp only [hu, show ¬ (r + 1 + (u : ℕ) + 1 < l + 2) by omega, ↓reduceIte]] <;>
          (congr 1; omega)]
    change (-1 : K) ^ (r + 1 + (m₀ + (l + 1))) * _ * _ = _
    simp only [pow_add, pow_succ' (discrepancy S c (n₀ + m₀ + l)) (r + 1)]; ring

private theorem auxMat_step (S : ℤ → K) {m' : ℕ} {c : Fin (m' + 2) → K}
    (hc0 : c 0 = 1) (n₀ : ℤ) (l r : ℕ) (n : ℤ) :
    (auxMat S c n₀ l r (n + 1)).det =
      ((-1 : K) ^ (m' + 1) * c (Fin.last (m' + 1))) * (auxMat S c n₀ l r n).det +
      ((auxMat S c n₀ l r (n + 1)).updateRow (Fin.natAdd (r + 1) 0)
        (fun j ↦ discrepancy S c (n + 1 + (j : ℤ)))).det := by
  let A := auxMat S c n₀ l r (n + 1); let piv0 : Fin ((r + 1) + (m' + 1)) := Fin.natAdd (r + 1) 0
  let coeff : Fin ((r + 1) + (m' + 1)) → K := fun i ↦
    if h : (i : ℕ) < r + 1 then 0 else c ⟨(i : ℕ) - (r + 1), by have := i.isLt; omega⟩
  have hsum_row : ∑ i, coeff i • A i =
      (fun j : Fin ((r + 1) + (m' + 1)) ↦ discrepancy S c (n + 1 + (j : ℤ))) +
        ((-c (Fin.last (m' + 1))) •
          fun j : Fin ((r + 1) + (m' + 1)) ↦ S (n + (j : ℤ) - (m' : ℤ))) := by
    ext j
    have hsplit : ∑ i : Fin ((r + 1) + (m' + 1)), coeff i * A i j =
        ∑ u : Fin (m' + 1), c u.castSucc * S (n + 1 + (j : ℤ) - (u : ℤ)) := by
      rw [Fin.sum_univ_add (f := fun i ↦ coeff i * A i j), Finset.sum_eq_zero (fun x _ ↦ by
        simp only [coeff, Fin.val_castAdd, dite_eq_left_iff.mpr fun h ↦ absurd x.isLt h, zero_mul]),
        zero_add]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [coeff, Fin.val_natAdd, Nat.not_lt.mpr (Nat.le_add_right (r + 1) u), ↓reduceDIte,
        Nat.add_sub_cancel_left, A, auxMat_bot]; rfl
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    rw [hsplit, discrepancy_apply, Fin.sum_univ_castSucc (n := m' + 1)]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [show n + 1 + (j : ℤ) - ((m' + 1 : ℕ) : ℤ) = n + (j : ℤ) - (m' : ℤ) by omega]; ring
  rw [show (auxMat S c n₀ l r (n + 1)).det = A.det from rfl,
    show A.det = (A.updateRow piv0 (∑ i, coeff i • A i)).det by
      rw [Matrix.det_updateRow_sum A piv0 coeff, show coeff piv0 = 1 by simp [coeff, piv0, hc0],
        one_smul],
    hsum_row, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, add_comm]
  congr 1; let τ : Equiv.Perm (Fin (m' + 1)) := (blockSwap m' 1).symm
  let σ : Equiv.Perm (Fin ((r + 1) + (m' + 1))) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl _) τ).trans finSumFinEquiv)
  have hperm_mat : A.updateRow piv0 (fun j ↦ S (n + (j : ℤ) - (m' : ℤ))) =
      (auxMat S c n₀ l r n).submatrix σ id := by
    ext i j; rcases finSumFinEquiv.surjective i with ⟨s | u, rfl⟩
    · have hne : finSumFinEquiv (Sum.inl s) ≠ piv0 := Fin.ne_of_val_ne (by
        simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, piv0, Fin.val_natAdd]
        exact (s.isLt.trans_le (Nat.le_add_right _ _)).ne)
      rw [Matrix.updateRow_ne hne, Matrix.submatrix_apply, id_eq,
        show σ (finSumFinEquiv (Sum.inl s)) = Fin.castAdd (m' + 1) s by simp [σ]]
      simp only [finSumFinEquiv_apply_left, A, auxMat, Matrix.of_apply, Fin.val_castAdd, s.isLt,
        ↓reduceIte]
    · rcases eq_or_ne u 0 with rfl | hu0
      · have hpiv_eq : finSumFinEquiv (Sum.inr (0 : Fin (m' + 1))) = piv0 := by simp [piv0]
        have hτ0 : τ 0 = Fin.last m' := (blockSwap m' 1).injective <| by
          rw [Equiv.apply_symm_apply]; exact Fin.ext (by rw [blockSwap_val_ge (by simp)]; simp)
        rw [hpiv_eq, Matrix.updateRow_self, Matrix.submatrix_apply, id_eq,
          show σ piv0 = Fin.natAdd (r + 1) (Fin.last m') by rw [← hpiv_eq]; simp [σ, hτ0],
          auxMat_bot, Fin.val_last]
      · have hu_val_ne : (u : ℕ) ≠ 0 := fun h ↦ hu0 (Fin.ext h)
        have hne : finSumFinEquiv (Sum.inr u) ≠ piv0 := Fin.ne_of_val_ne (by simp [piv0, hu_val_ne])
        let u_pred : Fin (m' + 1) := ⟨(u : ℕ) - 1, by have := u.isLt; omega⟩
        have hτu : τ u = u_pred := (blockSwap m' 1).injective <| by
          rw [Equiv.apply_symm_apply]; exact Fin.ext (by
            rw [blockSwap_val_lt (by dsimp [u_pred]; have := u.isLt; omega)]; dsimp [u_pred]; omega)
        rw [Matrix.updateRow_ne hne, Matrix.submatrix_apply, id_eq,
          show σ (finSumFinEquiv (Sum.inr u)) = Fin.natAdd (r + 1) u_pred by simp [σ, hτu],
          finSumFinEquiv_apply_right,
          show A (Fin.natAdd (r + 1) u) j = S (n + 1 + (j : ℤ) - (u : ℤ)) from
            auxMat_bot S c n₀ l r (n + 1) u j, auxMat_bot]
        congr 1; dsimp [u_pred]; omega
  have hsign : Equiv.Perm.sign σ = (-1 : ℤˣ) ^ m' := by
    dsimp only [σ]
    rw [Equiv.Perm.sign_trans_trans, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_refl, one_mul]
    simp [τ, sign_blockSwap]
  rw [hperm_mat, Matrix.det_permute, hsign]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
    Int.cast_one, pow_succ']; ring

private theorem auxMat_shift (S : ℤ → K) {m₀ : ℕ} {c : Fin (m₀ + 1) → K}
    (hc0 : c 0 = 1) {n₀ : ℤ} {l k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ l)
    (hd : ∀ t : ℤ, n₀ ≤ t → t ≤ n₀ + m₀ + l - 1 → discrepancy S c t = 0) :
    let r := l - k; let p := (-1 : K) ^ m₀ * c (Fin.last m₀)
    (auxMat S c n₀ l r (n₀ + k)).det =
      p ^ (k + 1) * (auxMat S c n₀ l r (n₀ - 1)).det +
      (-1 : K) ^ ((r + 2) * (m₀ - 1)) * (discrepancy S c (n₀ + m₀ + l)) ^ (r + 2) *
        outerTop S m₀ n₀ k := by
  intro r p; cases m₀ with
  | zero =>
    have hmat : auxMat S c n₀ l r (n₀ + k) = auxMat S c n₀ l r (n₀ - 1) := by
      ext i j; simp only [auxMat, Matrix.of_apply, show (i : ℕ) < r + 1 from i.isLt, ↓reduceIte]
    have hE0 : outerTop S (0 : ℕ) n₀ k = 0 := by
      rw [outerTop_apply]; exact entry_of_lt_neg_one S (by omega) _
    rw [show p = 1 by simp [p, hc0], one_pow, one_mul, hE0, mul_zero]
    exact (congrArg Matrix.det hmat).trans (add_zero _).symm
  | succ m' =>
    have hind : ∀ s : ℕ, s ≤ k → (auxMat S c n₀ l r (n₀ - 1 + s)).det =
        p ^ s * (auxMat S c n₀ l r (n₀ - 1)).det := fun s hs ↦ by
      induction s with
      | zero => simp
      | succ s ih =>
        have hstep_s := auxMat_step S hc0 n₀ l r (n₀ - 1 + s)
        have hrow0 : ((auxMat S c n₀ l r (n₀ - 1 + s + 1)).updateRow (Fin.natAdd (r + 1) 0)
            (fun j ↦ discrepancy S c (n₀ - 1 + s + 1 + (j : ℤ)))).det = 0 :=
          Matrix.det_eq_zero_of_row_eq_zero (Fin.natAdd (r + 1) 0) fun j ↦ by
            rw [Matrix.updateRow_self]; exact hd _ (by omega) (by have := j.isLt; omega)
        rw [hrow0, add_zero] at hstep_s
        rw [show n₀ - 1 + (s + 1 : ℕ) = (n₀ - 1 + s) + 1 by omega, hstep_s, ih (by omega),
          pow_succ']; dsimp [p]; ring
    have hfinal := auxMat_step S hc0 n₀ l r (n₀ + k - 1)
    rw [show n₀ + k - 1 + 1 = n₀ + k by omega] at hfinal
    rw [hfinal, show n₀ + k - 1 = n₀ - 1 + k by omega, hind k le_rfl]; dsimp only [p]
    rw [show (-1 : K) ^ (m' + 1) * c (Fin.last (m' + 1)) *
        (((-1 : K) ^ (m' + 1) * c (Fin.last (m' + 1))) ^ k * (auxMat S c n₀ l r (n₀ - 1)).det) =
        ((-1 : K) ^ (m' + 1) * c (Fin.last (m' + 1))) ^ (k + 1) *
          (auxMat S c n₀ l r (n₀ - 1)).det by rw [pow_succ']; ring]
    congr 1; let e_all : Fin (((r + 1) + m') + 1) ≃ Fin ((r + 1) + (m' + 1)) := finCongr (by omega)
    set Md := ((auxMat S c n₀ l r (n₀ + k)).updateRow (Fin.natAdd (r + 1) 0)
      (fun j ↦ discrepancy S c (n₀ + k + (j : ℤ)))).submatrix e_all e_all
    let piv0 : Fin (((r + 1) + m') + 1) := ⟨r + 1, by omega⟩
    have hpiv0_map : e_all piv0 = Fin.natAdd (r + 1) 0 := Fin.ext (by simp [e_all, piv0])
    have hpiv0_val : ∀ j : Fin (((r + 1) + m') + 1),
        Md piv0 j = discrepancy S c (n₀ + k + (j : ℤ)) := fun j ↦ by
      simp only [Md, Matrix.submatrix_apply, hpiv0_map, Matrix.updateRow_self, e_all,
        finCongr_apply, Fin.val_cast]
    rw [← Matrix.det_submatrix_equiv_self e_all, det_row_single Md piv0
      (Fin.last ((r + 1) + m')) (fun j hjL ↦ by
        have : (j : ℕ) < (r + 1) + m' :=
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) fun h ↦ hjL (Fin.ext h)
        rw [hpiv0_val]; exact hd _ (by omega) (by omega)),
      hpiv0_val, Fin.val_last, show n₀ + k + (((r + 1) + m' : ℕ) : ℤ) =
        n₀ + (m' + 1 : ℕ) + l by omega]
    set sub_last := Md.submatrix piv0.succAbove (Fin.last ((r + 1) + m')).succAbove
    have hne_piv : ∀ x : Fin ((r + 1) + m'), e_all (piv0.succAbove x) ≠ Fin.natAdd (r + 1) 0 :=
      fun x ↦ by rw [← hpiv0_map]; exact e_all.injective.ne (Fin.succAbove_ne _ _)
    have htop_l : ∀ (i : Fin (r + 1)) (j : Fin ((r + 1) + m')),
        sub_last (Fin.castAdd m' i) j = discrepancy S c (n₀ + l + 1 + (j : ℤ) - (i : ℤ)) :=
      fun i j ↦ by
        simp only [sub_last, Matrix.submatrix_apply, Fin.succAbove_last, Md,
          Matrix.updateRow_ne (hne_piv _)]
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp [piv0, i.isLt]))]
        simp only [auxMat, Matrix.of_apply, e_all, finCongr_apply, Fin.val_cast,
          Fin.val_castSucc, Fin.val_castAdd, i.isLt, ↓reduceIte]
    rw [show sub_last.det = (-1 : K) ^ ((r + 1) * m') *
        (discrepancy S c (n₀ + (m' + 1 : ℕ) + l)) ^ (r + 1) *
        outerTop S ((m' + 1 : ℕ) : ℤ) n₀ k by
      rw [det_upperRight sub_last (discrepancy S c (n₀ + (m' + 1 : ℕ) + l))
        (fun i j ↦ by rw [htop_l]; exact hd _ (by simp; omega) (by simp; omega))
        (fun i j hij ↦ by rw [htop_l]; exact hd _ (by simp; omega) (by simp; omega))
        (fun i ↦ by rw [htop_l]; congr 1; simp; omega)]
      congr 1; rw [outerTop_apply, show ((m' + 1 : ℕ) : ℤ) - 2 = (m' : ℤ) - 1 by omega]
      refine det_bot_toeplitz S (n₀ - 1 + k) m' fun u v ↦ ?_
      simp only [sub_last, Matrix.submatrix_apply, Fin.succAbove_last, Md,
        Matrix.updateRow_ne (hne_piv _)]
      rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (Nat.le_add_right _ _))]
      simp only [auxMat, Matrix.of_apply, e_all, finCongr_apply, Fin.val_cast, Fin.val_succ,
        Fin.val_natAdd, Fin.val_castSucc, show ¬ (r + 1 + (u : ℕ) + 1 < r + 1) by omega,
        ↓reduceIte]; congr 1; omega]
    simp only [piv0, Nat.add_sub_cancel,
      pow_succ' (discrepancy S c (n₀ + (m' + 1 : ℕ) + l)) (r + 1)]
    have hsgn : (-1 : K) ^ (r + 1 + ((r + 1) + m')) * (-1 : K) ^ ((r + 1) * m') =
        (-1 : K) ^ ((r + 2) * m') := by
      rw [← pow_add]; exact neg_one_pow_eq ⟨(r + 1) + (r + 2) * m', by ring⟩
    linear_combination (discrepancy S c (n₀ + (m' + 1 : ℕ) + l) *
      discrepancy S c (n₀ + (m' + 1 : ℕ) + l) ^ (r + 1) *
      outerTop S ((m' + 1 : ℕ) : ℤ) n₀ k) * hsgn

/-- **Third Frame Constraint (Lunnon 2001).** For every window `IsWindow S m₀ n₀ l` over a field
`K` and every `k` with `1 ≤ k ≤ l`, let `P, Q, R, S_ratio` be the four inner-frame geometric
ratios. Then the outer-frame entries `E_k, F_k, G_k, H_k` satisfy
`R * H_k / D_k = Q * E_k / A_k + (-1) ^ k * (P * F_k / B_k) - (-1) ^ k * (S_ratio * G_k / C_k)`. -/
theorem thirdFrameConstraint (S : ℤ → K) {m₀ n₀ : ℤ} {l k : ℕ}
    (hw : IsWindow S m₀ n₀ l) (hk1 : 1 ≤ k) (hkl : k ≤ l) :
    let P : K := innerTop S m₀ n₀ 1 / innerTop S m₀ n₀ 0
    let Q : K := innerLeft S m₀ n₀ 1 / innerLeft S m₀ n₀ 0
    let R : K := innerRight S m₀ n₀ l 1 / innerRight S m₀ n₀ l 0
    let S_ratio : K := innerBottom S m₀ n₀ l 1 / innerBottom S m₀ n₀ l 0
    R * outerBottom S m₀ n₀ l k / innerBottom S m₀ n₀ l k =
      Q * outerTop S m₀ n₀ k / innerTop S m₀ n₀ k +
        (-1 : K) ^ k * (P * outerLeft S m₀ n₀ k / innerLeft S m₀ n₀ k) -
        (-1 : K) ^ k * (S_ratio * outerRight S m₀ n₀ l k / innerRight S m₀ n₀ l k) := by
  have hm₀ : 0 ≤ m₀ := hw.1.1; lift m₀ to ℕ using hm₀
  obtain ⟨c, hc0, hclast, hd, hdL, hdR⟩ := recurrence_of_isWindow S hw
  obtain ⟨_, hP, hQ, hR, hS⟩ := innerFrame_ratios S hw hc0 hd hdR
  dsimp only at hP hQ hR hS ⊢; rw [hP, hQ, hR, hS]
  set p := (-1 : K) ^ m₀ * c (Fin.last m₀) with hp_def
  set α := discrepancy S c (n₀ - 1) with hα_def
  set β := discrepancy S c (n₀ + m₀ + l) with hβ_def
  set A0 := innerTop S m₀ n₀ 0 with hA0_def
  have hp_ne : p ≠ 0 := mul_ne_zero (pow_ne_zero m₀ (by norm_num : (-1 : K) ≠ 0)) hclast
  have hA0_ne : A0 ≠ 0 := (hw.2 0 (by omega)).1
  set r := l - k with hr_def; have hl_eq : l = r + k := by omega
  obtain ⟨hAk, hBk, hCk, hDk⟩ := innerFrame_forms S hc0 hd (i := k) (by omega)
  rw [← hp_def] at hAk hCk; rw [← hα_def] at hBk hDk
  rw [← hβ_def] at hCk hDk; rw [← hA0_def] at hAk hBk hCk hDk
  rw [show l + 1 - k = r + 1 by omega] at hCk hDk
  have hGk := outerRight_eq_auxMat S hc0 n₀ hkl
  have hHk := outerBottom_split S hc0 hk1 hkl hd
  have hXstep := auxMat_shift S hc0 hk1 hkl hd
  dsimp only at hHk hXstep
  rw [← hr_def] at hGk hHk hXstep
  rw [← hα_def, ← hβ_def] at hHk; rw [← hp_def, ← hβ_def] at hXstep
  rw [hHk, hGk, hXstep, hAk, hBk, hCk, hDk]
  set X0 := (auxMat S c n₀ l r (n₀ - 1)).det
  set Ek := outerTop S m₀ n₀ k with hEk_def; set Fk := outerLeft S m₀ n₀ k
  have hsgn_X : (-1 : K) ^ m₀ * (-1 : K) ^ ((r + 1) + k * (r + 1)) * (-1 : K) ^ ((r + 1) * m₀) =
      -((-1 : K) ^ k * (-1 : K) ^ (l + m₀) * (-1 : K) ^ ((k + m₀) * (r + 1))) := by
    rw [show -((-1 : K) ^ k * (-1 : K) ^ (l + m₀) * (-1 : K) ^ ((k + m₀) * (r + 1))) =
      (-1 : K) ^ (k + (l + m₀) + (k + m₀) * (r + 1) + 1) by
        rw [pow_succ, pow_add, pow_add]; ring, ← pow_add, ← pow_add]
    refine neg_one_pow_eq ⟨2 * m₀ + r + 1 + m₀ * r + k * r + 2 * k, ?_⟩; rw [hl_eq]; ring
  have hsgn_F : (-1 : K) ^ m₀ * (-1 : K) ^ ((r + 1) + (m₀ + l + 1) + (r + 1) * (k + m₀)) =
      (-1 : K) ^ k * (-1 : K) ^ ((k + m₀) * (r + 1)) := by
    rw [← pow_add, ← pow_add]
    refine neg_one_pow_eq ⟨m₀ + r + 1 + k + (k + m₀) * (r + 1), ?_⟩; rw [hl_eq]; ring
  have hsgn_E : (-1 : K) ^ k * (-1 : K) ^ (l + m₀) * (-1 : K) ^ ((r + 2) * (m₀ - 1)) * Ek =
      (-1 : K) ^ ((r + 1) * m₀) * Ek := by
    cases m₀ with
    | zero =>
      rw [show Ek = 0 by rw [hEk_def, outerTop_apply]; exact entry_of_lt_neg_one S (by omega) _]
      simp
    | succ m' =>
      congr 1; rw [Nat.add_sub_cancel, ← pow_add, ← pow_add]
      refine neg_one_pow_eq ⟨k + m' + (r + 1) * (m' + 1), ?_⟩; rw [hl_eq]; ring
  have hm1_ne : (-1 : K) ≠ 0 := by norm_num
  have hLHS :
      (-1 : K) ^ m₀ * p / β *
        ((-1 : K) ^ (r + 1 + k * (r + 1)) * α ^ (k + 1) * X0 +
          (-1 : K) ^ (r + 1 + (m₀ + l + 1) + (r + 1) * (k + m₀)) * β ^ (r + 2) * Fk) /
        ((-1 : K) ^ ((k + m₀) * (r + 1)) * α ^ k * β ^ (r + 1) * A0) =
      (-1 : K) ^ m₀ * (-1 : K) ^ (r + 1 + k * (r + 1)) * p * α * X0 /
          ((-1 : K) ^ ((k + m₀) * (r + 1)) * β * β ^ (r + 1) * A0) +
        (-1 : K) ^ k * (p * Fk / (α ^ k * A0)) := by
    have hβ2 : β ^ (r + 2) = β * β ^ (r + 1) := pow_succ' β (r + 1)
    have hα1 : α ^ (k + 1) = α * α ^ k := pow_succ' α k
    rw [hβ2, hα1]
    field_simp
    linear_combination (β * β ^ (r + 1) * Fk) * hsgn_F
  have hRHS3 :
      (-1 : K) ^ k *
        ((-1 : K) ^ (l + m₀) * α / β *
          (p ^ (k + 1) * X0 + (-1 : K) ^ ((r + 2) * (m₀ - 1)) * β ^ (r + 2) * Ek) /
          ((-1 : K) ^ ((r + 1) * m₀) * β ^ (r + 1) * (p ^ k * A0))) =
      (-1 : K) ^ k * (-1 : K) ^ (l + m₀) * p * α * X0 /
          ((-1 : K) ^ ((r + 1) * m₀) * β * β ^ (r + 1) * A0) +
        α * Ek / (p ^ k * A0) := by
    have hβ2 : β ^ (r + 2) = β * β ^ (r + 1) := pow_succ' β (r + 1)
    have hp1 : p ^ (k + 1) = p * p ^ k := pow_succ' p k
    rw [hβ2, hp1]
    field_simp
    linear_combination (β * β ^ (r + 1)) * hsgn_E
  rw [hLHS, hRHS3]
  have hXeq :
      (-1 : K) ^ m₀ * (-1 : K) ^ (r + 1 + k * (r + 1)) * p * α * X0 /
          ((-1 : K) ^ ((k + m₀) * (r + 1)) * β * β ^ (r + 1) * A0) =
      -((-1 : K) ^ k * (-1 : K) ^ (l + m₀) * p * α * X0 /
          ((-1 : K) ^ ((r + 1) * m₀) * β * β ^ (r + 1) * A0)) := by
    field_simp
    linear_combination X0 * hsgn_X
  rw [hXeq]
  ring

/-- Solved division form of the Third Frame Constraint:
for every window `IsWindow S m₀ n₀ l` over a field `K` and `1 ≤ k ≤ l`, `outerBottom S m₀ n₀ l k`
(`H_k`) is uniquely expressed in terms of the preceding rows. -/
theorem thirdFrameConstraint_div (S : ℤ → K) {m₀ n₀ : ℤ} {l k : ℕ}
    (hw : IsWindow S m₀ n₀ l) (hk1 : 1 ≤ k) (hkl : k ≤ l) :
    let P : K := innerTop S m₀ n₀ 1 / innerTop S m₀ n₀ 0
    let Q : K := innerLeft S m₀ n₀ 1 / innerLeft S m₀ n₀ 0
    let R : K := innerRight S m₀ n₀ l 1 / innerRight S m₀ n₀ l 0
    let S_ratio : K := innerBottom S m₀ n₀ l 1 / innerBottom S m₀ n₀ l 0
    outerBottom S m₀ n₀ l k =
      (Q * outerTop S m₀ n₀ k / innerTop S m₀ n₀ k +
        (-1 : K) ^ k * (P * outerLeft S m₀ n₀ k / innerLeft S m₀ n₀ k) -
        (-1 : K) ^ k * (S_ratio * outerRight S m₀ n₀ l k / innerRight S m₀ n₀ l k)) /
        (R / innerBottom S m₀ n₀ l k) := by
  have hfc := thirdFrameConstraint S hw hk1 hkl
  have hlaw := innerFrame_geometric_and_ratio_law S hw; dsimp only at hfc hlaw ⊢
  rw [← hfc, eq_div_iff (div_ne_zero hlaw.2.2.1 (hw.2 k (by omega)).2.2.2),
    mul_div_assoc', mul_comm]
end ThirdFrameConstraint

/-! ### 6. Non-vacuity witness over `ℚ` -/

section Witnesses

/-- Concrete non-vacuity witness over `ℚ` exercising `square_window_theorem`,
`innerFrame_geometric_and_ratio_law`, `secondFrameConstraint`, and `thirdFrameConstraint`:
the sequence agreeing with `2 ^ (k + 1)` on `[-1, 2]` and taking `-1` for `k < -1` and `11` for
`k > 2` admits a genuine `2 × 2` window `IsWindow S 1 0 2` with nontrivial inner-frame ratios
(`P = 2`, `Q = 3`) and explicit Second and Third Frame Constraints. -/
theorem exists_window_and_frameConstraints_rat :
    ∃ S : ℤ → ℚ, IsWindow S 1 0 2 ∧
      innerTop S 1 0 1 / innerTop S 1 0 0 = 2 ∧
      innerLeft S 1 0 1 / innerLeft S 1 0 0 = 3 ∧
      (innerTop S 1 0 1 / innerTop S 1 0 0) *
          (innerBottom S 1 0 2 1 / innerBottom S 1 0 2 0) =
        (-1 : ℚ) ^ 2 *
          ((innerLeft S 1 0 1 / innerLeft S 1 0 0) *
            (innerRight S 1 0 2 1 / innerRight S 1 0 2 0)) ∧
      (∀ k : ℕ, k ≤ 3 →
        innerBottom S 1 0 2 k =
          (-1 : ℚ) ^ (2 * k) * innerLeft S 1 0 k * innerRight S 1 0 2 k / innerTop S 1 0 k) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 2 →
        (innerRight S 1 0 2 1 / innerRight S 1 0 2 0) * outerBottom S 1 0 2 k /
            innerBottom S 1 0 2 k =
          (innerLeft S 1 0 1 / innerLeft S 1 0 0) * outerTop S 1 0 k / innerTop S 1 0 k +
            (-1 : ℚ) ^ k *
              ((innerTop S 1 0 1 / innerTop S 1 0 0) * outerLeft S 1 0 k / innerLeft S 1 0 k) -
            (-1 : ℚ) ^ k *
              ((innerBottom S 1 0 2 1 / innerBottom S 1 0 2 0) * outerRight S 1 0 2 k /
                innerRight S 1 0 2 k)) := by
  let S : ℤ → ℚ := fun k ↦ if k < -1 then -1 else if k ≤ 2 then (2 : ℚ) ^ (k + 1).toNat else 11
  let c : Fin 2 → ℚ := fun i ↦ if i = 0 then 1 else -2
  have hc0 : c 0 = 1 := rfl
  have hS_m2 : S (-2) = -1 := by norm_num [S]
  have hS_m1 : S (-1) = 1 := by norm_num [S]
  have hS_0 : S 0 = 2 := by norm_num [S]
  have hS_1 : S 1 = 4 := by norm_num [S]
  have hS_2 : S 2 = 8 := by norm_num [S]
  have hS_3 : S 3 = 11 := by norm_num [S]
  have hdisc : ∀ t : ℤ, discrepancy S c t = S t - 2 * S (t - 1) := fun t ↦ by
    rw [discrepancy_apply, Fin.sum_univ_two]
    simp only [c, Fin.isValue, ↓reduceIte, Fin.val_zero, Nat.cast_zero, sub_zero, one_mul,
      Fin.one_eq_zero_iff, Nat.reduceEqDiff, Fin.val_one, Nat.cast_one]
    ring
  have hd : ∀ t : ℤ, 0 ≤ t → t ≤ 2 → discrepancy S c t = 0 := fun t ht1 ht2 ↦ by
    rw [hdisc]
    have hcases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> norm_num [hS_m1, hS_0, hS_1, hS_2]
  have hdL : discrepancy S c (0 - 1) ≠ 0 := by
    rw [hdisc]; norm_num [hS_m1, hS_m2]
  have hdR : discrepancy S c (2 + 1) ≠ 0 := by
    rw [hdisc]; norm_num [hS_3, hS_2]
  have hne : entry S ((1 : ℕ) - 1) 0 ≠ 0 := by
    norm_num [entry_zero, hS_0]
  have hsw := square_window_theorem S (m₀ := 1) (n₀ := 0) (n_L := 0) (n_R := 2)
    hne hc0 le_rfl (by omega) hd hdL hdR
  have hw : IsWindow S 1 0 2 := by simpa using hsw.2.2.2
  have hP : innerTop S 1 0 1 / innerTop S 1 0 0 = 2 := by
    simp only [innerTop_apply]
    norm_num [entry_zero, hS_0, hS_m1]
  have hQ : innerLeft S 1 0 1 / innerLeft S 1 0 0 = 3 := by
    simp only [innerLeft_apply]
    norm_num [entry_one, entry_zero, hS_m2, hS_m1, hS_0]
  have hlaw := innerFrame_geometric_and_ratio_law S hw
  refine ⟨S, hw, hP, hQ, hlaw.2.2.2.2.2.2.2.2.1,
    fun k hk ↦ secondFrameConstraint S hw hk,
    fun k hk1 hk2 ↦ thirdFrameConstraint S hw hk1 hk2⟩

end Witnesses

end PaperLib.NumberWall
