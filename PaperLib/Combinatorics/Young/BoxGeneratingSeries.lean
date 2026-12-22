module

public import PaperLib.Combinatorics.Enumerative.CylindricPartition.CylindricLGV
public import PaperLib.Combinatorics.Young.CorePartition
public import PaperLib.Combinatorics.Young.DoubledPartition
public import PaperLib.Combinatorics.Young.FrobeniusSymbol
public import PaperLib.NumberTheory.QSeries.A2Bailey
public import Mathlib.RingTheory.PowerSeries.Inverse

import PaperLib.Combinatorics.Young.HookSum
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Box Generating Series, Self-Conjugate Odd Hooks, and Row-Multiplicity Division

Three classical enumerative and generating-series pillars for Young diagrams with bounded largest
part or row count: Gaussian $q$-binomial box enumeration and its `(q; q)_B⁻¹` series and
$m \to \infty$ limit, Sylvester's self-conjugate / distinct-odd-part bijection and `(-q; q^2)_L`,
and Euclidean division of row multiplicities modulo $t$ with row-periodic cell-sum invariance.

## Main declarations

- `YoungDiagram.BoxDiagram.sum_pow_card_eq_qBinom_of_semiring`,
  `YoungDiagram.BoxDiagram.sum_pow_card_eq_qBinom`, `YoungDiagram.intBoxEquivBoxDiagram`,
  `YoungDiagram.instFiniteColLenLeAndRowLenLe`,
  `YoungDiagram.tsum_pow_card_colLen_le_and_rowLen_le`.
- `PowerSeries.invQPochSeries`, `PowerSeries.powerSeriesMk_colLen_le_eq_invQPochSeries`,
  `PowerSeries.powerSeriesMk_rowLen_le_eq_invQPochSeries`,
  `PowerSeries.powerSeriesMk_colLen_le_and_rowLen_le_eq_qBinomZ`.
- `YoungDiagram.summable_pow_card_colLen_le`, `YoungDiagram.summable_pow_card_rowLen_le`,
  `YoungDiagram.tsum_pow_card_colLen_le`, `YoungDiagram.tsum_pow_card_rowLen_le`,
  `YoungDiagram.tendsto_qBinom_atTop_inv_qPochhammer`,
  `YoungDiagram.tendsto_qBinomZ_atTop_invQPoch`.
- `YoungDiagram.selfConjBoundedEquivPowerset`, `YoungDiagram.card_eq_sum_odd`,
  `YoungDiagram.selfConjBoundedEquivOddDistinct`,
  `YoungDiagram.forall_rowLen_le_two_mul_sub_one_iff`, `YoungDiagram.sum_pow_card_selfConjBounded`,
  `YoungDiagram.sum_pow_card_oddDistinctBounded`, `YoungDiagram.tsum_pow_card_selfConjBounded`,
  `PowerSeries.powerSeriesMk_selfConjBounded_eq_qPochhammer`.
- `YoungDiagram.repeatRows`, `YoungDiagram.IsBoundedRowMult`,
  `YoungDiagram.instFiniteBoundedRowMult`, `YoungDiagram.rowMultDivModEquiv`,
  `YoungDiagram.card_eq_mul_card_add_card`,
  `YoungDiagram.sum_cells_joinParts_repeatRows_of_periodic`,
  `YoungDiagram.card_filter_cells_content_mod_joinParts_repeatRows`.

## References

* Alexander Berkovich, Aritram Dhar, *On partitions with bounded largest part and fixed integral
  GBG-rank modulo primes*, arXiv:2312.15117 (2023) (source licensed under CC BY 4.0).
-/

public section
open scoped BigOperators Finset PowerSeries

private def subtypeEquivOfIff {α : Type*} {p q : α → Prop} (h : ∀ x, p x ↔ q x) :
    {x : α // p x} ≃ {x : α // q x} :=
  ⟨fun x ↦ ⟨x.val, (h x.val).mp x.property⟩, fun x ↦ ⟨x.val,
      (h x.val).mpr x.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-! ### 1. Gaussian $q$-Binomial Box Enumeration and Integer-Indexed Box Sums -/

namespace YoungDiagram

private theorem rowLen_zero_eq_zero_iff {μ : YoungDiagram} : μ.rowLen 0 = 0 ↔ μ = ⊥ :=
  ⟨fun h ↦ rowLen_injective (funext fun i ↦ by
    rw [rowLen_bot]; exact Nat.eq_zero_of_le_zero ((μ.rowLen_anti 0 i i.zero_le).trans_eq h)),
   fun h ↦ by simp [h]⟩

namespace BoxDiagram

private theorem eq_bot_of_zero {n m : ℕ} (h : n = 0 ∨ m = 0) (μ : BoxDiagram n m) :
    μ = ⟨⊥, fitsInBox_bot n m⟩ := by
  refine Subtype.ext ?_; rcases h with rfl | rfl
  · exact colLen_zero_eq_zero_iff.mp (Nat.le_zero.mp μ.colLen_zero_le)
  · exact rowLen_zero_eq_zero_iff.mp (Nat.le_zero.mp (μ.rowLen_le 0))

private def boxRowLeEquiv (n m : ℕ) :
    {μ : BoxDiagram (n + 1) (m + 1) // μ.val.rowLen 0 ≤ m} ≃ BoxDiagram (n + 1) m :=
  ⟨fun μ ↦ ⟨μ.val.val, fitsInBox_iff.mpr ⟨μ.val.colLen_zero_le, μ.property⟩⟩,
   fun ν ↦ ⟨⟨ν.val, fitsInBox_iff.mpr ⟨ν.colLen_zero_le, (ν.rowLen_le 0).trans (Nat.le_succ m)⟩⟩,
     ν.rowLen_le 0⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private def boxTopRowMaxEquiv (n m : ℕ) :
    {μ : BoxDiagram (n + 1) (m + 1) // ¬ μ.val.rowLen 0 ≤ m} ≃ BoxDiagram n (m + 1) where
  toFun μ := ⟨μ.val.val.eraseFirstRow, fitsInBox_iff.mpr ⟨by
    have := μ.val.colLen_zero_le; rw [colLen_eraseFirstRow]; omega, by
    rw [rowLen_eraseFirstRow]; exact (μ.val.val.rowLen_anti 0 1 (Nat.zero_le 1)).trans
      (μ.val.rowLen_le 0)⟩⟩
  invFun ν := ⟨⟨ν.val.insertRow (m + 1), fitsInBox_iff.mpr ⟨by
    rw [colLen_insertRow, ite_eq_left (Nat.succ_pos m)]; exact Nat.succ_le_succ ν.colLen_zero_le,
    by rw [rowLen_insertRow_zero_of_le (ν.rowLen_le 0)]⟩⟩, by
    change ¬ (ν.val.insertRow (m + 1)).rowLen 0 ≤ m
    rw [rowLen_insertRow_zero_of_le (ν.rowLen_le 0)]; omega⟩
  left_inv μ := by
    have htop : μ.val.val.rowLen 0 = m + 1 := by
        have := μ.val.rowLen_le 0; have := μ.property; omega
    have hins := insertRow_eraseFirstRow μ.val.val; rw [htop] at hins
    exact Subtype.ext (Subtype.ext hins)
  right_inv ν := Subtype.ext (eraseFirstRow_insertRow_of_rowLen_zero_le (ν.rowLen_le 0))

/-- **Gaussian $q$-binomial box generating polynomial**: over any semiring `R`, summing
`q ^ μ.1.card` over `BoxDiagram n m` (`μ.colLen 0 ≤ n` and `μ.rowLen 0 ≤ m`) yields
`QAnalogue.qBinom q (m + n) n`. -/
theorem sum_pow_card_eq_qBinom_of_semiring {R : Type*} [Semiring R] (q : R) (n m : ℕ) :
    ∑ μ : BoxDiagram n m, q ^ μ.val.card = QAnalogue.qBinom q (m + n) n := by
  suffices ∀ s n m, m + n = s →
      ∑ μ : BoxDiagram n m, q ^ μ.val.card = QAnalogue.qBinom q (m + n) n from this (m + n) n m rfl
  intro s; induction s with
  | zero =>
    intro n m hs; obtain ⟨rfl, rfl⟩ : n = 0 ∧ m = 0 := ⟨by omega, by omega⟩
    rw [Finset.sum_eq_single ⟨⊥, fitsInBox_bot 0 0⟩
      (fun μ _ hne ↦ absurd (eq_bot_of_zero (.inl rfl) μ) hne)
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [YoungDiagram.card]
  | succ s ih =>
    intro n m hs
    rcases n with _ | n
    · rw [Finset.sum_eq_single ⟨⊥, fitsInBox_bot 0 m⟩
        (fun μ _ hne ↦ absurd (eq_bot_of_zero (.inl rfl) μ) hne)
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [YoungDiagram.card]
    rcases m with _ | m
    · rw [Finset.sum_eq_single ⟨⊥, fitsInBox_bot (n + 1) 0⟩
        (fun μ _ hne ↦ absurd (eq_bot_of_zero (.inr rfl) μ) hne)
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [YoungDiagram.card]
    classical
    have hsplit := (Fintype.sum_equiv
      (Equiv.sumCompl (fun μ : BoxDiagram (n + 1) (m + 1) ↦ μ.val.rowLen 0 ≤ m))
      (Sum.elim (fun μ : {μ : BoxDiagram (n + 1) (m + 1) // μ.val.rowLen 0 ≤
          m} ↦ q ^ μ.val.val.card)
        (fun μ : {μ : BoxDiagram (n + 1) (m + 1) // ¬ μ.val.rowLen 0 ≤ m} ↦ q ^ μ.val.val.card))
      (fun μ : BoxDiagram (n + 1) (m + 1) ↦ q ^ μ.val.card)
      (fun s ↦ by rcases s with _ | _ <;> rfl)).symm
    rw [hsplit, Fintype.sum_sum_type]
    have hle : ∑ μ : {μ : BoxDiagram (n + 1) (m + 1) // μ.val.rowLen 0 ≤ m}, q ^ μ.val.val.card =
        QAnalogue.qBinom q (m + (n + 1)) (n + 1) := by
      rw [Fintype.sum_equiv (boxRowLeEquiv n m) (fun μ ↦ q ^ μ.val.val.card)
          (fun ν ↦ q ^ ν.val.card)
        (fun _ ↦ rfl), ih (n + 1) m (by omega)]
    have hgt : ∑ μ : {μ : BoxDiagram (n + 1) (m + 1) // ¬ μ.val.rowLen 0 ≤ m}, q ^ μ.val.val.card =
        q ^ (m + 1) * QAnalogue.qBinom q (m + 1 + n) n := by
      rw [Fintype.sum_equiv (boxTopRowMaxEquiv n m) (fun μ ↦ q ^ μ.val.val.card)
        (fun ν ↦ q ^ (m + 1) * q ^ ν.val.card) (fun μ ↦ by
          have htop : μ.val.val.rowLen 0 = m + 1 := by
              have := μ.val.rowLen_le 0; have := μ.property; omega
          have hcard := card_eraseFirstRow_add_rowLen_zero μ.val.val
          rw [htop, add_comm] at hcard; rw [← hcard, pow_add]; rfl),
        ← Finset.mul_sum, ih n (m + 1) (by omega)]
    dsimp only [Sum.elim_inl, Sum.elim_inr]
    rw [hle, hgt, show m + 1 + (n + 1) = (m + n + 1) + 1 by omega,
      QAnalogue.qBinom_succ_succ' q (m + n + 1) n, show m + (n + 1) = m + n + 1 by omega,
      show m + 1 + n = m + n + 1 by omega, show m + n + 1 - n = m + 1 by omega]

/-- **Gaussian $q$-binomial box generating polynomial**: over any commutative ring `R`, summing
`q ^ μ.1.card` over `BoxDiagram n m` (`μ.colLen 0 ≤ n` and `μ.rowLen 0 ≤ m`) yields
`QAnalogue.qBinom q (m + n) n`. -/
theorem sum_pow_card_eq_qBinom {R : Type*} [CommRing R] (q : R) (n m : ℕ) :
    ∑ μ : BoxDiagram n m, q ^ μ.val.card = QAnalogue.qBinom q (m + n) n :=
  sum_pow_card_eq_qBinom_of_semiring q n m

end BoxDiagram

/-- Equivalence between `{μ : YoungDiagram // (μ.colLen 0 : ℤ) ≤ b ∧ (μ.rowLen 0 : ℤ) ≤ a}` and
`BoxDiagram b.toNat a.toNat` when `0 ≤ a` and `0 ≤ b`. -/
def intBoxEquivBoxDiagram {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    {μ : YoungDiagram // (μ.colLen 0 : ℤ) ≤ b ∧ (μ.rowLen 0 : ℤ) ≤ a} ≃
      BoxDiagram b.toNat a.toNat :=
  ⟨fun μ ↦ ⟨μ.val, fitsInBox_iff.mpr
      ⟨by have := μ.property.1; omega, by have := μ.property.2; omega⟩⟩,
   fun ν ↦ ⟨ν.val, ⟨by have := ν.colLen_zero_le; omega, by have := ν.rowLen_le 0; omega⟩⟩,
   fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem intBoxEquivBoxDiagram_apply_val {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (μ : {μ : YoungDiagram // (μ.colLen 0 : ℤ) ≤ b ∧ (μ.rowLen 0 : ℤ) ≤ a}) :
    (intBoxEquivBoxDiagram ha hb μ).val = μ.val := (rfl)

@[simp, grind =] theorem intBoxEquivBoxDiagram_symm_apply_val {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ν : BoxDiagram b.toNat a.toNat) : ((intBoxEquivBoxDiagram ha hb).symm ν).val = ν.val := (rfl)

/-- When `a < 0 ∨ b < 0`, no Young diagram satisfies `(μ.colLen 0 : ℤ) ≤ b` and
`(μ.rowLen 0 : ℤ) ≤ a`. -/
theorem isEmpty_colLen_le_and_rowLen_le_of_neg {a b : ℤ} (h : a < 0 ∨ b < 0) :
    IsEmpty {μ : YoungDiagram // (μ.colLen 0 : ℤ) ≤ b ∧ (μ.rowLen 0 : ℤ) ≤ a} :=
  ⟨fun ⟨_, _, _⟩ ↦ by rcases h with ha | hb <;> omega⟩

/-- For all `a b : ℤ`, `{μ : YoungDiagram // (μ.colLen 0 : ℤ) ≤ b ∧ (μ.rowLen 0 : ℤ) ≤ a}` is
finite. -/
instance instFiniteColLenLeAndRowLenLe (a b : ℤ) :
    Finite {μ : YoungDiagram // (μ.colLen 0 : ℤ) ≤ b ∧ (μ.rowLen 0 : ℤ) ≤ a} := by
  by_cases hab : 0 ≤ a ∧ 0 ≤ b
  · exact Finite.of_equiv _ (intBoxEquivBoxDiagram hab.1 hab.2).symm
  · have := isEmpty_colLen_le_and_rowLen_le_of_neg (a := a) (b := b) (by omega); infer_instance

/-- **Integer-indexed Gaussian $q$-binomial box `tsum` identity**: for all `a b : ℤ` and any
topological commutative ring `R`, summing `q ^ μ.1.card` over Young diagrams with
`(μ.colLen 0 : ℤ) ≤ b` and `(μ.rowLen 0 : ℤ) ≤ a` equals
`PaperLib.CylindricPartition.qBinomZ q (a + b) b`. -/
theorem tsum_pow_card_colLen_le_and_rowLen_le {R : Type*} [CommRing R] [TopologicalSpace R]
    (q : R) (a b : ℤ) :
    (∑' μ : {μ : YoungDiagram // (μ.colLen 0 : ℤ) ≤ b ∧ (μ.rowLen 0 : ℤ) ≤ a}, q ^ μ.val.card) =
      PaperLib.CylindricPartition.qBinomZ q (a + b) b := by
  by_cases hab : 0 ≤ a ∧ 0 ≤ b
  · rw [← (intBoxEquivBoxDiagram hab.1 hab.2).symm.tsum_eq, tsum_fintype,
      PaperLib.CylindricPartition.qBinomZ_of_nonneg q (by omega) hab.2,
      show (a + b).toNat = a.toNat + b.toNat by omega]
    exact BoxDiagram.sum_pow_card_eq_qBinom q b.toNat a.toNat
  · have hneg : a < 0 ∨ b < 0 := by omega
    have := isEmpty_colLen_le_and_rowLen_le_of_neg hneg; rw [tsum_empty]
    exact hneg.elim (fun _ ↦ (PaperLib.CylindricPartition.qBinomZ_of_lt q (by omega)).symm)
      fun hb ↦ (PaperLib.CylindricPartition.qBinomZ_of_neg_right q hb).symm

end YoungDiagram

/-! ### 2. Formal Power-Series Generating Identities in `R⟦X⟧` -/

namespace PowerSeries

/-- For `1 ≤ d` and `n : ℕ`, the constant coefficient of `(X^d; X^d)_n` in `R⟦X⟧` is `1`. -/
@[simp, grind =] theorem constantCoeff_qPochhammer_X_pow_self (R : Type*) [CommRing R] {d : ℕ}
    (hd : 1 ≤ d) (n : ℕ) :
    constantCoeff (TauCeti.qPochhammer (X ^ d : R⟦X⟧) (X ^ d : R⟦X⟧) n) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [TauCeti.qPochhammer_succ, map_mul, ih, one_mul, map_sub, map_one, map_mul, map_pow,
      constantCoeff_X, zero_pow (Nat.ne_of_gt hd), zero_mul, sub_zero]

/-- Integer-indexed formal unit inverse of `(X^d; X^d)_m` in `R⟦X⟧` for `1 ≤ d`: equal to the unit
inverse of `(X^d; X^d)_{m.toNat}` when `0 ≤ m` and `0` when `m < 0`. -/
noncomputable def invQPochSeries (R : Type*) [CommRing R] (d : ℕ) (hd : 1 ≤ d) (m : ℤ) : R⟦X⟧ :=
  if 0 ≤ m then expand d (Nat.ne_of_gt hd) ((TauCeti.qPochhammer (X : R⟦X⟧) X m.toNat).invOfUnit 1)
  else 0

private theorem expand_qPochhammer_X_self (R : Type*) [CommRing R] {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    expand d (Nat.ne_of_gt hd) (TauCeti.qPochhammer (X : R⟦X⟧) X n) =
      TauCeti.qPochhammer (X ^ d : R⟦X⟧) (X ^ d : R⟦X⟧) n := by
  rw [← AlgHom.coe_toRingHom, TauCeti.map_qPochhammer]; simp

private theorem expand_invOfUnit_qPochhammer_X_self (R : Type*) [CommRing R] {d : ℕ} (hd : 1 ≤ d)
    (n : ℕ) : expand d (Nat.ne_of_gt hd) ((TauCeti.qPochhammer (X : R⟦X⟧) X n).invOfUnit 1) =
      (TauCeti.qPochhammer (X ^ d : R⟦X⟧) (X ^ d : R⟦X⟧) n).invOfUnit 1 := by
  have hc1 : constantCoeff (TauCeti.qPochhammer (X : R⟦X⟧) X n) = 1 := by
    simp
  have hmul : expand d (Nat.ne_of_gt hd) ((TauCeti.qPochhammer (X : R⟦X⟧) X n).invOfUnit 1) *
      TauCeti.qPochhammer (X ^ d : R⟦X⟧) (X ^ d : R⟦X⟧) n = 1 := by
    rw [← expand_qPochhammer_X_self R hd n, ← map_mul, invOfUnit_mul _ 1 hc1, map_one]
  have h := congrArg (· * (TauCeti.qPochhammer (X ^ d : R⟦X⟧) (X ^ d : R⟦X⟧) n).invOfUnit 1) hmul
  rwa [mul_assoc, mul_invOfUnit _ 1 (constantCoeff_qPochhammer_X_pow_self R hd n), mul_one,
    one_mul] at h

/-- Characterization of `PowerSeries.invQPochSeries` via `PowerSeries.invOfUnit` on
`(X^d; X^d)_{m.toNat}`. -/
theorem invQPochSeries_def (R : Type*) [CommRing R] (d : ℕ) (hd : 1 ≤ d) (m : ℤ) :
    invQPochSeries R d hd m =
      if 0 ≤ m then (TauCeti.qPochhammer (X ^ d : R⟦X⟧) (X ^ d : R⟦X⟧) m.toNat).invOfUnit 1
      else 0 := by
  unfold invQPochSeries; split_ifs with hm
  · exact expand_invOfUnit_qPochhammer_X_self R hd m.toNat
  · rfl

@[simp, grind =] theorem invQPochSeries_of_neg (R : Type*) [CommRing R] (d : ℕ) (hd : 1 ≤ d)
    {m : ℤ} (hm : m < 0) : invQPochSeries R d hd m = 0 := by
  rw [invQPochSeries_def, ite_eq_right (not_le.mpr hm)]

/-- Evaluation of `PowerSeries.invQPochSeries` at nonnegative `m : ℤ`. -/
theorem invQPochSeries_of_nonneg (R : Type*) [CommRing R] (d : ℕ) (hd : 1 ≤ d) {m : ℤ}
    (hm : 0 ≤ m) : invQPochSeries R d hd m =
      (TauCeti.qPochhammer (X ^ d : R⟦X⟧) (X ^ d : R⟦X⟧) m.toNat).invOfUnit 1 := by
  rw [invQPochSeries_def, ite_eq_left hm]

@[simp, grind =] theorem invQPochSeries_natCast (R : Type*) [CommRing R] (d : ℕ) (hd : 1 ≤ d)
    (n : ℕ) : invQPochSeries R d hd (n : ℤ) =
      (TauCeti.qPochhammer (X ^ d : R⟦X⟧) (X ^ d : R⟦X⟧) n).invOfUnit 1 := by
  simp [invQPochSeries_def]

@[simp, grind =] theorem invQPochSeries_zero (R : Type*) [CommRing R] (d : ℕ) (hd : 1 ≤ d) :
    invQPochSeries R d hd 0 = 1 := by
  have h : (1 : R⟦X⟧) * (1 : R⟦X⟧).invOfUnit 1 = 1 := mul_invOfUnit 1 1 (by simp)
  rw [one_mul] at h; simpa [h] using invQPochSeries_natCast R d hd 0

/-- For `0 ≤ m`, multiplying `(X^d; X^d)_{m.toNat}` by `invQPochSeries R d hd m` yields `1`. -/
theorem qPochhammer_mul_invQPochSeries (R : Type*) [CommRing R] (d : ℕ) (hd : 1 ≤ d) {m : ℤ}
    (hm : 0 ≤ m) :
    TauCeti.qPochhammer (X ^ d : R⟦X⟧) (X ^ d : R⟦X⟧) m.toNat * invQPochSeries R d hd m = 1 := by
  rw [invQPochSeries_of_nonneg R d hd hm]
  exact mul_invOfUnit _ 1 (constantCoeff_qPochhammer_X_pow_self R hd m.toNat)

/-- Commuted inverse identity `invQPochSeries R d hd m * (X^d; X^d)_{m.toNat} = 1` for `0 ≤ m`. -/
theorem invQPochSeries_mul_qPochhammer (R : Type*) [CommRing R] (d : ℕ) (hd : 1 ≤ d) {m : ℤ}
    (hm : 0 ≤ m) :
    invQPochSeries R d hd m * TauCeti.qPochhammer (X ^ d : R⟦X⟧) (X ^ d : R⟦X⟧) m.toNat = 1 := by
  rw [mul_comm, qPochhammer_mul_invQPochSeries R d hd hm]

private theorem powerSeriesMk_natCard_fiber_eq_sum_X_pow {R : Type*} [CommRing R] {α : Type*}
    [Fintype α] (w : α → ℕ) {d : ℕ} (hd : 1 ≤ d) :
    PowerSeries.mk (fun k ↦ if d ∣ k then (Nat.card {x : α // w x = k / d} : R) else 0) =
      ∑ x : α, (X ^ d : R⟦X⟧) ^ w x := by
  classical
  ext k; rw [coeff_mk, map_sum]; simp_rw [← pow_mul, coeff_X_pow]; split_ifs with hdk
  · obtain ⟨m, rfl⟩ := hdk
    rw [Nat.mul_div_cancel_left m hd, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.sum_boole]
    congr 2; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h ▸ rfl, fun h ↦ Nat.eq_of_mul_eq_mul_left hd h.symm⟩
  · exact (Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun hk ↦ absurd ⟨w x, hk⟩ hdk).symm

private theorem finite_youngDiagram_card' (k : ℕ) : Finite {μ : YoungDiagram // μ.card = k} :=
  Finite.of_equiv k.Partition YoungDiagram.equivPartition.symm

private theorem rowLen_zero_le_card (μ : YoungDiagram) : μ.rowLen 0 ≤ μ.card := by
  rcases eq_or_ne μ ⊥ with rfl | hne; · simp
  rw [YoungDiagram.card_eq_sum_range_rowLen μ le_rfl]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr
    (Nat.pos_of_ne_zero (mt YoungDiagram.colLen_zero_eq_zero_iff.mp hne)))

private def rowLenSuccSplitEquiv (n k : ℕ) (hk : n + 1 ≤ k) :
    {μ : YoungDiagram // μ.rowLen 0 ≤ n + 1 ∧ μ.card = k} ≃
      {μ : YoungDiagram // μ.rowLen 0 ≤ n ∧ μ.card = k} ⊕
        {ν : YoungDiagram // ν.rowLen 0 ≤ n + 1 ∧ ν.card = k - (n + 1)} where
  toFun μ := if h : μ.val.rowLen 0 ≤ n then Sum.inl ⟨μ.val, h, μ.property.2⟩
    else Sum.inr ⟨μ.val.eraseFirstRow, by
      rw [YoungDiagram.rowLen_eraseFirstRow]
      exact (μ.val.rowLen_anti 0 1 (Nat.zero_le 1)).trans μ.property.1, by
      have := μ.property.1; have := YoungDiagram.card_eraseFirstRow_add_rowLen_zero μ.val; omega⟩
  invFun s := match s with
    | Sum.inl μ => ⟨μ.val, μ.property.1.trans (Nat.le_succ n), μ.property.2⟩
    | Sum.inr ν => ⟨ν.val.insertRow (n +
        1), by rw [YoungDiagram.rowLen_insertRow_zero_of_le ν.property.1],
        by rw [YoungDiagram.card_insertRow, ν.property.2]; omega⟩
  left_inv μ := by
    apply Subtype.ext; dsimp only; split_ifs with h; · rfl
    have htop : μ.val.rowLen 0 = n + 1 := by have := μ.property.1; omega
    have hins := YoungDiagram.insertRow_eraseFirstRow μ.val; rwa [htop] at hins
  right_inv s := by
    rcases s with μ | ν; · dsimp only; rw [dite_eq_left μ.property.1]
    dsimp only; have hnot : ¬ (ν.val.insertRow (n + 1)).rowLen 0 ≤ n := by
      rw [YoungDiagram.rowLen_insertRow_zero_of_le ν.property.1]; omega
    rw [dite_eq_right hnot]
    exact congrArg Sum.inr (Subtype.ext (YoungDiagram.eraseFirstRow_insertRow_of_rowLen_zero_le
      ν.property.1))

private theorem powerSeriesMk_rowLen_le_nat_mul_qPochhammer_one (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.mk (fun k ↦ (Nat.card {μ : YoungDiagram // μ.rowLen 0 ≤ n ∧ μ.card = k} : R)) *
        TauCeti.qPochhammer (X : R⟦X⟧) X n = 1 := by
  induction n with
  | zero =>
    rw [TauCeti.qPochhammer_zero, mul_one]; ext k; rw [coeff_mk, coeff_one]
    by_cases hk : k = 0
    · subst hk; have : Unique {μ : YoungDiagram // μ.rowLen 0 ≤ 0 ∧ μ.card = 0} :=
        ⟨⟨⊥, by simp⟩, fun μ ↦ Subtype.ext (YoungDiagram.rowLen_zero_eq_zero_iff.mp
          (Nat.le_zero.mp μ.property.1))⟩
      rw [ite_eq_left rfl, Nat.card_unique, Nat.cast_one]
    · have : IsEmpty {μ : YoungDiagram // μ.rowLen 0 ≤ 0 ∧ μ.card = k} := ⟨fun ⟨_, h0, hk'⟩ ↦ hk
        (by rw [YoungDiagram.rowLen_zero_eq_zero_iff.mp (Nat.le_zero.mp h0)] at hk'
            exact hk'.symm)⟩
      rw [ite_eq_right hk, Nat.card_eq_zero.mpr (Or.inl inferInstance), Nat.cast_zero]
  | succ n ih =>
    have hstep : PowerSeries.mk
          (fun k ↦ (Nat.card {μ : YoungDiagram // μ.rowLen 0 ≤ n + 1 ∧ μ.card = k} : R)) *
          (1 - (X : R⟦X⟧) ^ (n + 1)) =
        PowerSeries.mk (fun k ↦ (Nat.card {μ : YoungDiagram // μ.rowLen 0 ≤ n ∧ μ.card = k} : R)) :=
      PowerSeries.ext fun k ↦ by
        rw [mul_sub, mul_one, map_sub, coeff_mk, coeff_mk, coeff_mul_X_pow']
        have hfin (m c : ℕ) : Finite {μ : YoungDiagram // μ.rowLen 0 ≤ m ∧ μ.card = c} := by
          have := finite_youngDiagram_card' c
          exact Finite.of_injective (fun x : {μ : YoungDiagram // μ.rowLen 0 ≤ m ∧ μ.card = c} ↦
            (⟨x.val, x.property.2⟩ : {μ : YoungDiagram // μ.card = c}))
            fun _ _ h ↦ by have hv := congrArg Subtype.val h; exact Subtype.ext hv
        split_ifs with hnk
        · rw [coeff_mk, Nat.card_congr (rowLenSuccSplitEquiv n k hnk),
            @Nat.card_sum _ _ (hfin n k) (hfin (n + 1) (k - (n + 1))), Nat.cast_add,
            add_sub_cancel_right]
        · rw [sub_zero]; congr 1; exact Nat.card_congr (subtypeEquivOfIff fun μ ↦
            ⟨fun ⟨_, hc⟩ ↦ ⟨by have := rowLen_zero_le_card μ; omega, hc⟩,
             fun ⟨h, hc⟩ ↦ ⟨h.trans (Nat.le_succ n), hc⟩⟩)
    rw [TauCeti.qPochhammer_succ, ← pow_succ',
      mul_comm (TauCeti.qPochhammer (X : R⟦X⟧) X n) (1 - X ^ (n + 1)), ← mul_assoc, hstep, ih]

/-- **Bounded-row formal power series identity**: for `1 ≤ d` and `B : ℤ`, the formal power series
in `R⟦X⟧` enumerating Young diagrams with `(μ.rowLen 0 : ℤ) ≤ B` weighted by `X ^ (d * μ.card)`
equals `PowerSeries.invQPochSeries R d hd B`. -/
theorem powerSeriesMk_rowLen_le_eq_invQPochSeries (R : Type*) [CommRing R] {d : ℕ} (hd : 1 ≤ d)
    (B : ℤ) : PowerSeries.mk (fun k ↦ if d ∣ k then
        (Nat.card {μ : YoungDiagram // (μ.rowLen 0 : ℤ) ≤ B ∧ μ.card = k / d} : R) else 0) =
      invQPochSeries R d hd B := by
  by_cases hB : 0 ≤ B
  · have hc1 : constantCoeff (TauCeti.qPochhammer (X : R⟦X⟧) X B.toNat) = 1 := by
      simp
    have h1 : PowerSeries.mk
        (fun k ↦ (Nat.card {μ : YoungDiagram // μ.rowLen 0 ≤ B.toNat ∧ μ.card = k} : R)) =
        (TauCeti.qPochhammer (X : R⟦X⟧) X B.toNat).invOfUnit 1 := by
      have h := congrArg (· * (TauCeti.qPochhammer (X : R⟦X⟧) X B.toNat).invOfUnit 1)
        (powerSeriesMk_rowLen_le_nat_mul_qPochhammer_one R B.toNat)
      rwa [mul_assoc, mul_invOfUnit _ 1 hc1, mul_one, one_mul] at h
    rw [invQPochSeries, ite_eq_left hB, ← h1]
    ext k; rw [coeff_mk, coeff_expand d (Nat.ne_of_gt hd)]; split_ifs with hdk
    · rw [coeff_mk]; congr 1; exact Nat.card_congr (subtypeEquivOfIff fun _ ↦ by omega)
    · rfl
  · rw [invQPochSeries_of_neg R d hd (not_le.mp hB)]; ext k; rw [coeff_mk, map_zero]; split_ifs
    · have : IsEmpty {μ : YoungDiagram // (μ.rowLen 0 : ℤ) ≤ B ∧ μ.card = k / d} :=
        ⟨fun ⟨_, h, _⟩ ↦ by omega⟩
      rw [Nat.card_eq_zero.mpr (Or.inl inferInstance), Nat.cast_zero]
    · rfl

/-- **Bounded-column formal power series identity**: for `1 ≤ d` and `B : ℤ`, the formal power
series in `R⟦X⟧` enumerating Young diagrams with `(μ.colLen 0 : ℤ) ≤ B` weighted by
`X ^ (d * μ.card)` equals `PowerSeries.invQPochSeries R d hd B`. -/
theorem powerSeriesMk_colLen_le_eq_invQPochSeries (R : Type*) [CommRing R] {d : ℕ} (hd : 1 ≤ d)
    (B : ℤ) : PowerSeries.mk (fun k ↦ if d ∣ k then
        (Nat.card {μ : YoungDiagram // (μ.colLen 0 : ℤ) ≤ B ∧ μ.card = k / d} : R) else 0) =
      invQPochSeries R d hd B := by
  rw [← powerSeriesMk_rowLen_le_eq_invQPochSeries R hd B]
  ext k; simp only [coeff_mk]; split_ifs with hdk
  · congr 1; exact Nat.card_congr
      (⟨fun μ ↦ ⟨μ.val.transpose, by simpa using μ.property.1, by simpa using μ.property.2⟩,
        fun μ ↦ ⟨μ.val.transpose, by simpa using μ.property.1, by simpa using μ.property.2⟩,
      fun μ ↦ Subtype.ext (YoungDiagram.transpose_transpose μ.val),
      fun μ ↦ Subtype.ext (YoungDiagram.transpose_transpose μ.val)⟩ :
      {μ : YoungDiagram // (μ.colLen 0 : ℤ) ≤ B ∧ μ.card = k / d} ≃
        {μ : YoungDiagram // (μ.rowLen 0 : ℤ) ≤ B ∧ μ.card = k / d})
  · rfl

/-- Specialization of `PowerSeries.powerSeriesMk_colLen_le_eq_invQPochSeries` at `d = 1`. -/
theorem powerSeriesMk_colLen_le_one_eq_invQPochSeries (R : Type*) [CommRing R] (B : ℤ) :
    PowerSeries.mk (fun k ↦ (Nat.card {μ : YoungDiagram // (μ.colLen 0 : ℤ) ≤ B ∧ μ.card = k} : R))
      = invQPochSeries R 1 le_rfl B := by
  simpa using powerSeriesMk_colLen_le_eq_invQPochSeries R le_rfl B

/-- Specialization of `PowerSeries.powerSeriesMk_rowLen_le_eq_invQPochSeries` at `d = 1`. -/
theorem powerSeriesMk_rowLen_le_one_eq_invQPochSeries (R : Type*) [CommRing R] (B : ℤ) :
    PowerSeries.mk (fun k ↦ (Nat.card {μ : YoungDiagram // (μ.rowLen 0 : ℤ) ≤ B ∧ μ.card = k} : R))
      = invQPochSeries R 1 le_rfl B := by
  simpa using powerSeriesMk_rowLen_le_eq_invQPochSeries R le_rfl B

/-- Multiplicative-inverse form of the bounded-column generating series for `n : ℕ` and `1 ≤ d`. -/
theorem powerSeriesMk_colLen_le_nat_mul_qPochhammer (R : Type*) [CommRing R] {d : ℕ} (hd : 1 ≤ d)
    (n : ℕ) : PowerSeries.mk (fun k ↦ if d ∣ k then
        (Nat.card {μ : YoungDiagram // μ.colLen 0 ≤ n ∧ μ.card = k / d} : R) else 0) *
      TauCeti.qPochhammer (X ^ d : R⟦X⟧) (X ^ d : R⟦X⟧) n = 1 := by
  have hcast : PowerSeries.mk (fun k ↦ if d ∣ k then
        (Nat.card {μ : YoungDiagram // μ.colLen 0 ≤ n ∧ μ.card = k / d} : R) else 0) =
      PowerSeries.mk (fun k ↦ if d ∣ k then
        (Nat.card {μ : YoungDiagram // (μ.colLen 0 : ℤ) ≤ (n : ℤ) ∧ μ.card = k / d} : R) else 0) :=
    PowerSeries.ext fun k ↦ by
      simp only [coeff_mk]; split_ifs
      · congr 1; exact Nat.card_congr (subtypeEquivOfIff fun _ ↦
          ⟨fun ⟨h, hc⟩ ↦ ⟨Int.ofNat_le.mpr h, hc⟩, fun ⟨h, hc⟩ ↦ ⟨Int.ofNat_le.mp h, hc⟩⟩)
      · rfl
  rw [hcast, powerSeriesMk_colLen_le_eq_invQPochSeries R hd (n : ℤ),
    show TauCeti.qPochhammer (X ^ d : R⟦X⟧) (X ^ d : R⟦X⟧) n =
      TauCeti.qPochhammer (X ^ d : R⟦X⟧) (X ^ d : R⟦X⟧) (n : ℤ).toNat by simp,
    invQPochSeries_mul_qPochhammer R d hd (Int.natCast_nonneg n)]

/-- **Box generating power series identity**: for `1 ≤ d` and `a b : ℤ`, the formal power series in
`R⟦X⟧` enumerating Young diagrams with `(μ.colLen 0 : ℤ) ≤ b` and `(μ.rowLen 0 : ℤ) ≤ a` weighted by
`X ^ (d * μ.card)` equals `PaperLib.CylindricPartition.qBinomZ (X ^ d : R⟦X⟧) (a + b) b`. -/
theorem powerSeriesMk_colLen_le_and_rowLen_le_eq_qBinomZ (R : Type*) [CommRing R] {d : ℕ}
    (hd : 1 ≤ d) (a b : ℤ) : PowerSeries.mk (fun k ↦ if d ∣ k then (Nat.card {μ : YoungDiagram //
        (μ.colLen 0 : ℤ) ≤ b ∧ (μ.rowLen 0 : ℤ) ≤ a ∧ μ.card = k / d} : R) else 0) =
      PaperLib.CylindricPartition.qBinomZ (X ^ d : R⟦X⟧) (a + b) b := by
  by_cases hab : 0 ≤ a ∧ 0 ≤ b
  · rw [PaperLib.CylindricPartition.qBinomZ_of_nonneg _ (by omega) hab.2,
      show (a + b).toNat = a.toNat + b.toNat by omega,
      ← YoungDiagram.BoxDiagram.sum_pow_card_eq_qBinom (X ^ d : R⟦X⟧) b.toNat a.toNat,
      ← powerSeriesMk_natCard_fiber_eq_sum_X_pow
        (fun μ : YoungDiagram.BoxDiagram b.toNat a.toNat ↦ μ.val.card) hd]
    ext k; simp only [coeff_mk]; split_ifs with hdk
    · congr 1; exact Nat.card_congr
        (⟨fun ⟨μ, _, _, hc⟩ ↦ ⟨⟨μ, YoungDiagram.fitsInBox_iff.mpr ⟨by omega, by omega⟩⟩, hc⟩,
          fun ⟨ν, hc⟩ ↦ ⟨ν.val, by have := ν.colLen_zero_le; omega, by have := ν.rowLen_le 0; omega,
            hc⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
          {μ : YoungDiagram // (μ.colLen 0 : ℤ) ≤ b ∧ (μ.rowLen 0 : ℤ) ≤ a ∧ μ.card = k / d} ≃
            {ν : YoungDiagram.BoxDiagram b.toNat a.toNat // ν.val.card = k / d})
    · rfl
  · have hneg : a < 0 ∨ b < 0 := by omega
    have hrhs : PaperLib.CylindricPartition.qBinomZ (X ^ d : R⟦X⟧) (a + b) b = 0 :=
      hneg.elim (fun _ ↦ PaperLib.CylindricPartition.qBinomZ_of_lt _ (by omega))
        (PaperLib.CylindricPartition.qBinomZ_of_neg_right _)
    rw [hrhs]; ext k; rw [coeff_mk, map_zero]; split_ifs
    · have : IsEmpty {μ : YoungDiagram //
          (μ.colLen 0 : ℤ) ≤ b ∧ (μ.rowLen 0 : ℤ) ≤ a ∧ μ.card = k / d} :=
        ⟨fun ⟨_, _, _, _⟩ ↦ by rcases hneg with ha | hb <;> omega⟩
      rw [Nat.card_eq_zero.mpr (Or.inl inferInstance), Nat.cast_zero]
    · rfl

end PowerSeries

/-! ### 3. Complex Analytic Bounded-Row Series and $m \to \infty$ Gaussian $q$-Binomial Limits -/

namespace YoungDiagram

private theorem one_sub_pow_ne_zero_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (m : ℕ) : 1 - q ^ (m + 1) ≠ 0 := fun h ↦ by
  have hlt := (norm_pow q (m + 1)).trans_lt (pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m))
  rw [(sub_eq_zero.mp h).symm, norm_one] at hlt; exact lt_irrefl 1 hlt

private theorem qBinom_eq_qPochhammer_shift_mul_inv {K : Type*} [Field K] {q : K}
    (hq : ∀ k : ℕ, 1 - q ^ (k + 1) ≠ 0) (m n : ℕ) : QAnalogue.qBinom q (m + n) n =
      TauCeti.qPochhammer (q * q ^ m) q n * (TauCeti.qPochhammer q q n)⁻¹ := by
  have hden : TauCeti.qPochhammer q q m ≠ 0 := QSeries.A2Bailey.qPochhammer_self_ne_zero hq m
  rw [QSeries.A2Bailey.qBinom_eq_qPochhammer_mul_invQPoch hq (m + n) n,
    show ((m + n : ℕ) : ℤ) - (n : ℤ) = (m : ℤ) by omega, QSeries.A2Bailey.invQPoch_natCast,
    QSeries.A2Bailey.invQPoch_natCast, TauCeti.qPochhammer_add q q m n]
  calc TauCeti.qPochhammer q q m * TauCeti.qPochhammer (q * q ^ m) q n *
          (TauCeti.qPochhammer q q n)⁻¹ * (TauCeti.qPochhammer q q m)⁻¹
      = (TauCeti.qPochhammer q q m * (TauCeti.qPochhammer q q m)⁻¹) *
          (TauCeti.qPochhammer (q * q ^ m) q n * (TauCeti.qPochhammer q q n)⁻¹) := by ring
    _ = TauCeti.qPochhammer (q * q ^ m) q n * (TauCeti.qPochhammer q q n)⁻¹ := by
          rw [mul_inv_cancel₀ hden, one_mul]

/-- For `q : ℂ` with `‖q‖ < 1` and `n : ℕ`, `QAnalogue.qBinom q (m + n) n` converges to
`(TauCeti.qPochhammer q q n)⁻¹` as `m → ∞`. -/
theorem tendsto_qBinom_atTop_inv_qPochhammer {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    Filter.Tendsto (fun m : ℕ ↦ QAnalogue.qBinom q (m + n) n)
      Filter.atTop (nhds (TauCeti.qPochhammer q q n)⁻¹) := by
  simp_rw [qBinom_eq_qPochhammer_shift_mul_inv (one_sub_pow_ne_zero_of_norm_lt_one hq) _ n]
  have hprod : ∀ k, Filter.Tendsto (fun m : ℕ ↦ TauCeti.qPochhammer (q * q ^ m) q k)
      Filter.atTop (nhds 1) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      simp_rw [TauCeti.qPochhammer_succ]
      have h0 : Filter.Tendsto (fun m : ℕ ↦ q * q ^ m * q ^ k) Filter.atTop (nhds 0) := by
        simpa using (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq)).mul
          tendsto_const_nhds
      simpa using ih.mul (tendsto_const_nhds.sub h0)
  simpa using (hprod n).mul tendsto_const_nhds

/-- For `q : ℂ` with `‖q‖ < 1` and `B : ℤ`, `PaperLib.CylindricPartition.qBinomZ q (m + B) B`
converges to `QSeries.A2Bailey.invQPoch q B` as `m → ∞`. -/
theorem tendsto_qBinomZ_atTop_invQPoch {q : ℂ} (hq : ‖q‖ < 1) (B : ℤ) :
    Filter.Tendsto (fun m : ℕ ↦ PaperLib.CylindricPartition.qBinomZ q ((m : ℤ) + B) B)
      Filter.atTop (nhds (QSeries.A2Bailey.invQPoch q B)) := by
  by_cases hB : 0 ≤ B
  · rw [QSeries.A2Bailey.invQPoch_of_nonneg q hB]
    refine (tendsto_qBinom_atTop_inv_qPochhammer hq B.toNat).congr fun m ↦ ?_
    rw [PaperLib.CylindricPartition.qBinomZ_of_nonneg q (by omega) hB,
      show ((m : ℤ) + B).toNat = m + B.toNat by omega]
  · rw [QSeries.A2Bailey.invQPoch_of_neg q (not_le.mp hB)]
    exact tendsto_const_nhds.congr fun m ↦
      (PaperLib.CylindricPartition.qBinomZ_of_neg_right q (not_le.mp hB)).symm

/-- Dual-index Gaussian $q$-binomial limit: for `q : ℂ` with `‖q‖ < 1` and `B : ℤ`,
`PaperLib.CylindricPartition.qBinomZ q (m + B) m` converges to `QSeries.A2Bailey.invQPoch q B` as
`m → ∞`. -/
theorem tendsto_qBinomZ_self_atTop_invQPoch {q : ℂ} (hq : ‖q‖ < 1) (B : ℤ) :
    Filter.Tendsto (fun m : ℕ ↦ PaperLib.CylindricPartition.qBinomZ q ((m : ℤ) + B) (m : ℤ))
      Filter.atTop (nhds (QSeries.A2Bailey.invQPoch q B)) := by
  by_cases hB : 0 ≤ B
  · refine (tendsto_qBinomZ_atTop_invQPoch hq B).congr fun m ↦ ?_
    rw [PaperLib.CylindricPartition.qBinomZ_of_nonneg q (by omega) hB,
      PaperLib.CylindricPartition.qBinomZ_of_nonneg q (by omega) (Int.natCast_nonneg m),
      show ((m : ℤ) + B).toNat = m + B.toNat by omega, Int.toNat_natCast]
    have hsym := QAnalogue.qBinom_sub_self q (n := m + B.toNat) (k := B.toNat) (by omega)
    rw [Nat.add_sub_cancel_right] at hsym; exact hsym.symm
  · rw [QSeries.A2Bailey.invQPoch_of_neg q (not_le.mp hB)]
    exact tendsto_const_nhds.congr fun m ↦
      (PaperLib.CylindricPartition.qBinomZ_of_lt q (by omega)).symm

private def transposeRowLeColLeEquiv (B : ℤ) :
    {μ : YoungDiagram // (μ.rowLen 0 : ℤ) ≤ B} ≃ {μ : YoungDiagram // (μ.colLen 0 : ℤ) ≤ B} :=
  ⟨fun μ ↦ ⟨μ.val.transpose, by simpa using μ.property⟩, fun μ ↦ ⟨μ.val.transpose, by simpa using
      μ.property⟩,
   fun μ ↦ Subtype.ext (transpose_transpose μ.val), fun μ ↦ Subtype.ext (transpose_transpose μ.val)⟩

/-- Absolute summability of `q ^ μ.1.card` over Young diagrams with `(μ.colLen 0 : ℤ) ≤ B` for
`q : ℂ` with `‖q‖ < 1`. -/
theorem summable_norm_pow_card_colLen_le {q : ℂ} (hq : ‖q‖ < 1) (B : ℤ) :
    Summable (fun μ : {μ : YoungDiagram // (μ.colLen 0 : ℤ) ≤ B} ↦ ‖q ^ μ.val.card‖) := by
  by_cases hB : 0 ≤ B
  · set n := B.toNat; set r : ℝ := ‖q‖; have hr0 : 0 ≤ r := norm_nonneg q
    have hr_ne : ∀ k : ℕ, 1 - r ^ (k + 1) ≠ 0 := fun k hk ↦ by
      have hlt : r ^ (k + 1) < 1 := pow_lt_one₀ hr0 hq (Nat.succ_ne_zero k); linarith
    have hpoch_pos : 0 < TauCeti.qPochhammer r r n := TauCeti.qPochhammer_pos hq hr0 hq.le n
    refine summable_of_sum_le (fun _ ↦ norm_nonneg _)
      (c := (TauCeti.qPochhammer r r n)⁻¹) fun s ↦ ?_
    let M := s.sup fun μ ↦ μ.val.rowLen 0
    let emb : {μ // μ ∈ s} → BoxDiagram n M := fun x ↦
      ⟨x.val.val, fitsInBox_iff.mpr ⟨by have := x.val.property; omega,
        Finset.le_sup (f := fun y ↦ y.val.rowLen 0) x.property⟩⟩
    have hinj : Function.Injective emb := fun _ _ heq ↦ by
      have hv := congrArg Subtype.val heq; exact Subtype.ext (Subtype.ext hv)
    have hsum_le : ∑ μ ∈ s, ‖q ^ μ.val.card‖ ≤ ∑ ν : BoxDiagram n M, r ^ ν.val.card := by
      calc ∑ μ ∈ s, ‖q ^ μ.val.card‖
          = ∑ x ∈ s.attach, (fun ν : BoxDiagram n M ↦ r ^ ν.val.card) (emb x) := by
            rw [← Finset.sum_attach]
            exact Finset.sum_congr rfl fun _ _ ↦ by simp [emb, norm_pow, r]
        _ = ∑ ν ∈ s.attach.image emb, r ^ ν.val.card :=
            (Finset.sum_image (f := fun ν : BoxDiagram n M ↦ r ^ ν.val.card)
              (s := s.attach) hinj.injOn).symm
        _ ≤ ∑ ν : BoxDiagram n M, r ^ ν.val.card :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ pow_nonneg hr0 _
    have hprod_le : ∀ k, 0 ≤ TauCeti.qPochhammer (r * r ^ M) r k ∧
        TauCeti.qPochhammer (r * r ^ M) r k ≤ 1 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [TauCeti.qPochhammer_succ]
        have hle1 : r * r ^ M * r ^ k ≤ 1 := by
          rw [← pow_succ', ← pow_add]; exact pow_le_one₀ hr0 hq.le
        have hnn : 0 ≤ r * r ^ M * r ^ k :=
          mul_nonneg (mul_nonneg hr0 (pow_nonneg hr0 M)) (pow_nonneg hr0 k)
        exact ⟨mul_nonneg ih.1 (by linarith),
          (mul_le_of_le_one_right ih.1 (by linarith)).trans ih.2⟩
    calc ∑ μ ∈ s, ‖q ^ μ.val.card‖
        ≤ QAnalogue.qBinom r (M + n) n := hsum_le.trans_eq (BoxDiagram.sum_pow_card_eq_qBinom r n M)
      _ = TauCeti.qPochhammer (r * r ^ M) r n * (TauCeti.qPochhammer r r n)⁻¹ :=
          qBinom_eq_qPochhammer_shift_mul_inv hr_ne M n
      _ ≤ 1 * (TauCeti.qPochhammer r r n)⁻¹ :=
          mul_le_mul_of_nonneg_right (hprod_le n).2 (inv_nonneg.mpr hpoch_pos.le)
      _ = (TauCeti.qPochhammer r r n)⁻¹ := one_mul _
  · have : IsEmpty {μ : YoungDiagram // (μ.colLen 0 : ℤ) ≤ B} := ⟨fun ⟨_, h⟩ ↦ by omega⟩
    exact summable_empty

/-- Summability of `q ^ μ.1.card` over Young diagrams with `(μ.colLen 0 : ℤ) ≤ B` for `q : ℂ`
with `‖q‖ < 1`. -/
theorem summable_pow_card_colLen_le {q : ℂ} (hq : ‖q‖ < 1) (B : ℤ) :
    Summable (fun μ : {μ : YoungDiagram // (μ.colLen 0 : ℤ) ≤ B} ↦ q ^ μ.val.card) :=
  (summable_norm_pow_card_colLen_le hq B).of_norm

/-- Absolute summability of `q ^ μ.1.card` over Young diagrams with `(μ.rowLen 0 : ℤ) ≤ B` for
`q : ℂ` with `‖q‖ < 1`. -/
theorem summable_norm_pow_card_rowLen_le {q : ℂ} (hq : ‖q‖ < 1) (B : ℤ) :
    Summable (fun μ : {μ : YoungDiagram // (μ.rowLen 0 : ℤ) ≤ B} ↦ ‖q ^ μ.val.card‖) :=
  ((transposeRowLeColLeEquiv B).summable_iff.mpr
    (summable_norm_pow_card_colLen_le hq B)).congr fun _ ↦ by simp [transposeRowLeColLeEquiv]

/-- Summability of `q ^ μ.1.card` over Young diagrams with `(μ.rowLen 0 : ℤ) ≤ B` for `q : ℂ`
with `‖q‖ < 1`. -/
theorem summable_pow_card_rowLen_le {q : ℂ} (hq : ‖q‖ < 1) (B : ℤ) :
    Summable (fun μ : {μ : YoungDiagram // (μ.rowLen 0 : ℤ) ≤ B} ↦ q ^ μ.val.card) :=
  (summable_norm_pow_card_rowLen_le hq B).of_norm

/-- **Complex analytic bounded-column series identity**: for `q : ℂ` with `‖q‖ < 1` and `B : ℤ`,
`∑' μ : {μ // (μ.colLen 0 : ℤ) ≤ B}, q ^ μ.1.card = QSeries.A2Bailey.invQPoch q B`. -/
theorem tsum_pow_card_colLen_le {q : ℂ} (hq : ‖q‖ < 1) (B : ℤ) :
    (∑' μ : {μ : YoungDiagram // (μ.colLen 0 : ℤ) ≤ B}, q ^ μ.val.card) =
      QSeries.A2Bailey.invQPoch q B := by
  by_cases hB : 0 ≤ B
  · classical
    set n := B.toNat; have hsum := (summable_pow_card_colLen_le hq B).hasSum
    let boxEmb (m : ℕ) : BoxDiagram n m ↪ {μ : YoungDiagram // (μ.colLen 0 : ℤ) ≤ B} :=
      ⟨fun ν ↦ ⟨ν.val, by have := ν.colLen_zero_le; omega⟩,
       fun _ _ h ↦ by have hv := congrArg Subtype.val h; exact Subtype.ext hv⟩
    let S (m : ℕ) : Finset {μ : YoungDiagram // (μ.colLen 0 : ℤ) ≤ B} := Finset.univ.map (boxEmb m)
    have hS_atTop : Filter.Tendsto S Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop.mpr fun s ↦ Filter.eventually_atTop.mpr
        ⟨s.sup fun μ ↦ μ.val.rowLen 0, fun m hm μ hμ ↦ Finset.mem_map.mpr
          ⟨⟨μ.val, fitsInBox_iff.mpr ⟨by have := μ.property; omega,
            (Finset.le_sup (f := fun x ↦ x.val.rowLen 0) hμ).trans hm⟩⟩, Finset.mem_univ _, rfl⟩⟩
    have htend2 : Filter.Tendsto (fun m : ℕ ↦ ∑ μ ∈ S m, q ^ μ.val.card)
        Filter.atTop (nhds (QSeries.A2Bailey.invQPoch q B)) := by
      rw [QSeries.A2Bailey.invQPoch_of_nonneg q hB]
      refine (tendsto_qBinom_atTop_inv_qPochhammer hq n).congr fun m ↦ ?_
      rw [← BoxDiagram.sum_pow_card_eq_qBinom q n m]
      exact (Finset.sum_map Finset.univ (boxEmb m) (fun μ ↦ q ^ μ.val.card)).symm
    exact tendsto_nhds_unique (hsum.comp hS_atTop) htend2
  · have : IsEmpty {μ : YoungDiagram // (μ.colLen 0 : ℤ) ≤ B} := ⟨fun ⟨_, h⟩ ↦ by omega⟩
    rw [tsum_empty, QSeries.A2Bailey.invQPoch_of_neg q (not_le.mp hB)]

/-- **Complex analytic bounded-row series identity**: for `q : ℂ` with `‖q‖ < 1` and `B : ℤ`,
`∑' μ : {μ // (μ.rowLen 0 : ℤ) ≤ B}, q ^ μ.1.card = QSeries.A2Bailey.invQPoch q B`. -/
theorem tsum_pow_card_rowLen_le {q : ℂ} (hq : ‖q‖ < 1) (B : ℤ) :
    (∑' μ : {μ : YoungDiagram // (μ.rowLen 0 : ℤ) ≤ B}, q ^ μ.val.card) =
      QSeries.A2Bailey.invQPoch q B := by
  rw [← tsum_pow_card_colLen_le hq B,
    ← (transposeRowLeColLeEquiv B).tsum_eq (fun μ ↦ q ^ μ.val.card)]
  exact tsum_congr fun _ ↦ by simp [transposeRowLeColLeEquiv]

/-! ### 4. Sylvester's Self-Conjugate / Distinct-Odd-Part Bijection and `(-q; q^2)_L` -/

/-- A Young diagram `μ` is self-conjugate (`μ.transpose = μ`) iff
`μ.frobeniusTop = μ.frobeniusBot`. -/
theorem transpose_eq_self_iff_frobeniusTop_eq_frobeniusBot {μ : YoungDiagram} :
    μ.transpose = μ ↔ μ.frobeniusTop = μ.frobeniusBot :=
  ⟨fun h ↦ by simpa [h] using frobeniusTop_transpose μ, fun h ↦
    eq_of_frobeniusTop_eq_and_frobeniusBot_eq
      ((frobeniusTop_transpose μ).trans h.symm) ((frobeniusBot_transpose μ).trans h)⟩

/-- For self-conjugate Young diagrams, `colLen 0 ≤ L` is equivalent to `rowLen 0 ≤ L`. -/
theorem transpose_eq_self_and_colLen_zero_le_iff_rowLen_zero_le {μ : YoungDiagram} {L : ℕ} :
    (μ.transpose = μ ∧ μ.colLen 0 ≤ L) ↔ (μ.transpose = μ ∧ μ.rowLen 0 ≤ L) :=
  and_congr_right fun h ↦ by rw [← colLen_transpose, h]

private theorem frobeniusTop_subset_range_of_selfConj {μ : YoungDiagram} {L : ℕ}
    (hconj : μ.transpose = μ) (hcol : μ.colLen 0 ≤ L) : μ.frobeniusTop ⊆ Finset.range L := by
  rcases eq_or_ne μ ⊥ with rfl | hne; · simp
  have hA := Finset.ne_empty_iff_nonempty.mp (mt frobeniusTop_eq_empty_iff.mp hne)
  have hbot := transpose_eq_self_iff_frobeniusTop_eq_frobeniusBot.mp hconj
  have hrec : ofFrobeniusSets μ.frobeniusTop μ.frobeniusTop rfl = μ := by
    simpa [← hbot] using ofFrobeniusSets_frobenius μ
  have hmax : μ.frobeniusTop.max' hA + 1 ≤ L := by
    rw [← colLen_zero_ofFrobeniusSets rfl hA, hrec]; exact hcol
  exact fun a ha ↦ Finset.mem_range.mpr ((Finset.le_max' _ a ha).trans_lt (by omega))

private theorem colLen_zero_ofFrobeniusSets_self_le {A : Finset ℕ} {L : ℕ}
    (hA : A ⊆ Finset.range L) : (ofFrobeniusSets A A rfl).colLen 0 ≤ L := by
  rcases A.eq_empty_or_nonempty with rfl | hne; · simp
  rw [colLen_zero_ofFrobeniusSets rfl hne]
  have := Finset.mem_range.mp (hA (Finset.max'_mem A hne)); omega

/-- **Sylvester's Frobenius arm-set bijection**: self-conjugate Young diagrams with at most `L`
rows correspond bijectively to subsets of `Finset.range L` via `μ ↦ μ.frobeniusTop`. -/
def selfConjBoundedEquivPowerset (L : ℕ) :
    {μ : YoungDiagram // μ.transpose = μ ∧ μ.colLen 0 ≤ L} ≃
      {A : Finset ℕ // A ∈ Finset.powerset (Finset.range L)} where
  toFun μ := ⟨μ.val.frobeniusTop,
    Finset.mem_powerset.mpr (frobeniusTop_subset_range_of_selfConj μ.property.1 μ.property.2)⟩
  invFun A := ⟨ofFrobeniusSets A.val A.val rfl, ⟨ofFrobeniusSets_transpose A.val A.val rfl,
    colLen_zero_ofFrobeniusSets_self_le (Finset.mem_powerset.mp A.property)⟩⟩
  left_inv μ := Subtype.ext <| by
    have hbot := transpose_eq_self_iff_frobeniusTop_eq_frobeniusBot.mp μ.property.1
    simpa [← hbot] using ofFrobeniusSets_frobenius μ.val
  right_inv A := Subtype.ext (frobeniusTop_ofFrobeniusSets A.val A.val rfl)

@[simp, grind =] theorem selfConjBoundedEquivPowerset_apply_val (L : ℕ)
    (μ : {μ : YoungDiagram // μ.transpose = μ ∧ μ.colLen 0 ≤ L}) :
    (selfConjBoundedEquivPowerset L μ).val = μ.val.frobeniusTop := (rfl)

@[simp, grind =] theorem selfConjBoundedEquivPowerset_symm_apply_val (L : ℕ)
    (A : {A : Finset ℕ // A ∈ Finset.powerset (Finset.range L)}) :
    ((selfConjBoundedEquivPowerset L).symm A).val = ofFrobeniusSets A.val A.val rfl := (rfl)

/-- Finite-type instance on `{μ : YoungDiagram // μ.transpose = μ ∧ μ.colLen 0 ≤ L}`. -/
instance instFintypeSelfConjBounded (L : ℕ) :
    Fintype {μ : YoungDiagram // μ.transpose = μ ∧ μ.colLen 0 ≤ L} :=
  Fintype.ofEquiv _ (selfConjBoundedEquivPowerset L).symm

/-- Principal diagonal hook-sum formula for self-conjugate Young diagrams:
`μ.1.card = ∑ a ∈ (selfConjBoundedEquivPowerset L μ).1, (2 * a + 1)`. -/
theorem card_eq_sum_odd (L : ℕ) (μ : {μ : YoungDiagram // μ.transpose = μ ∧ μ.colLen 0 ≤ L}) :
    μ.val.card = ∑ a ∈ (selfConjBoundedEquivPowerset L μ).val, (2 * a + 1) := by
  have hbot := transpose_eq_self_iff_frobeniusTop_eq_frobeniusBot.mp μ.property.1
  rw [selfConjBoundedEquivPowerset_apply_val, card_eq_durfee_add_sum_top_bot, ← hbot,
    ← card_frobeniusTop, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul,
    mul_one]
  omega

private theorem oddStrict_anti (A : Finset ℕ) :
    Antitone (fun r : Fin A.card ↦ 2 * betaDescElem A r + 1) := fun _ _ hij ↦
  Nat.add_le_add_right (Nat.mul_le_mul_left 2 ((strictAnti_betaDescElem A).antitone hij)) 1

private def oddStrictOfFinset (A : Finset ℕ) : YoungDiagram :=
  ofRowLensFin (fun r : Fin A.card ↦ 2 * betaDescElem A r + 1) (oddStrict_anti A)

private theorem rowLen_oddStrictOfFinset_of_lt (A : Finset ℕ) {i : ℕ} (hi : i < A.card) :
    (oddStrictOfFinset A).rowLen i = 2 * betaDescElem A ⟨i, hi⟩ + 1 :=
  rowLen_ofRowLensFin _ (oddStrict_anti A) ⟨i, hi⟩

private theorem colLen_zero_oddStrictOfFinset (A : Finset ℕ) :
    (oddStrictOfFinset A).colLen 0 = A.card := by
  refine le_antisymm (colLen_zero_ofRowLensFin_le _ _) ?_
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos; · omega
  have hmem : (A.card - 1, 0) ∈ oddStrictOfFinset A := by
    rw [mem_iff_lt_rowLen, rowLen_oddStrictOfFinset_of_lt A (Nat.sub_lt hpos Nat.one_pos)]
    exact Nat.succ_pos _
  have := mem_iff_lt_colLen.mp hmem; omega

private theorem card_oddStrictOfFinset (A : Finset ℕ) :
    (oddStrictOfFinset A).card = ∑ a ∈ A, (2 * a + 1) := by
  rw [oddStrictOfFinset, card_ofRowLensFin]
  refine Finset.sum_bij (fun r _ ↦ betaDescElem A r) (fun r _ ↦ betaDescElem_mem A r)
    (fun _ _ _ _ h ↦ (strictAnti_betaDescElem A).injective h) (fun a ha ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨k, rfl⟩ : a ∈ Set.range (A.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
  exact ⟨Fin.rev k, Finset.mem_univ _, by rw [betaDescElem_apply, Fin.rev_rev]⟩

private def oddHalfSet (ν : YoungDiagram) : Finset ℕ :=
  (Finset.range (ν.colLen 0)).image fun i ↦ ν.rowLen i / 2

private theorem oddStrictOfFinset_oddHalfSet {ν : YoungDiagram} (hstrict : ν.IsStrictPartition)
    (hodd : ∀ i < ν.colLen 0, Odd (ν.rowLen i)) : oddStrictOfFinset (oddHalfSet ν) = ν := by
  have hanti : StrictAntiOn (fun i ↦ ν.rowLen i / 2) (Set.Iio (ν.colLen 0)) := fun i hi j hj hij ↦
    by have hlt := hstrict.strictAntiOn hi hj hij
       obtain ⟨a, ha⟩ := hodd i hi; obtain ⟨b, hb⟩ := hodd j hj; dsimp only; rw [ha, hb] at hlt ⊢
       omega
  have hcard : (oddHalfSet ν).card = ν.colLen 0 := by
    rw [oddHalfSet, Finset.card_image_of_injOn, Finset.card_range]
    exact fun _ hi _ hj ↦ hanti.injOn (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  have hbd (r : Fin (oddHalfSet ν).card) : betaDescElem (oddHalfSet ν) r = ν.rowLen r / 2 := by
    have hfun : (fun k : Fin (oddHalfSet ν).card ↦ ν.rowLen (Fin.rev k) / 2) =
        ⇑((oddHalfSet ν).orderEmbOfFin rfl) := Finset.orderEmbOfFin_unique rfl
      (fun k ↦ Finset.mem_image.mpr ⟨Fin.rev k, Finset.mem_range.mpr (hcard ▸ (Fin.rev k).isLt),
        rfl⟩) (fun k₁ k₂ hlt ↦ hanti (hcard ▸ (Fin.rev k₂).isLt) (hcard ▸ (Fin.rev k₁).isLt)
          (Fin.rev_lt_rev.mpr hlt))
    have hc := congrFun hfun (Fin.rev r); rw [Fin.rev_rev] at hc; exact hc.symm
  refine rowLen_injective (funext fun i ↦ ?_); by_cases hi : i < ν.colLen 0
  · have hi' : i < (oddHalfSet ν).card := hcard ▸ hi
    rw [rowLen_oddStrictOfFinset_of_lt _ hi', hbd ⟨i, hi'⟩]
    obtain ⟨k, hk⟩ := hodd i hi; dsimp only; omega
  · rw [oddStrictOfFinset, rowLen_ofRowLensFin_eq_zero_of_le _ _ (hcard ▸ Nat.not_lt.mp hi),
      rowLen_eq_zero_iff.mpr (Nat.not_lt.mp hi)]

private def powersetRangeEquivOddDistinct (L : ℕ) :
    {A : Finset ℕ // A ∈ Finset.powerset (Finset.range L)} ≃
      {ν : YoungDiagram // ν.IsStrictPartition ∧
        ∀ i < ν.colLen 0, Odd (ν.rowLen i) ∧ (ν.rowLen i : ℤ) ≤ 2 * (L : ℤ) - 1} where
  toFun A := ⟨oddStrictOfFinset A.val, by
    rw [isStrictPartition_iff_strictAntiOn, colLen_zero_oddStrictOfFinset]; intro i hi j hj hij
    rw [rowLen_oddStrictOfFinset_of_lt A.val hi, rowLen_oddStrictOfFinset_of_lt A.val hj]
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left
      (strictAnti_betaDescElem A.val (Fin.mk_lt_mk.mpr hij)) Nat.two_pos) 1, fun i hi ↦ by
      rw [colLen_zero_oddStrictOfFinset] at hi; rw [rowLen_oddStrictOfFinset_of_lt A.val hi]
      have hmem := Finset.mem_range.mp (Finset.mem_powerset.mp A.property
          (betaDescElem_mem A.val ⟨i, hi⟩))
      exact ⟨⟨betaDescElem A.val ⟨i, hi⟩, rfl⟩, by omega⟩⟩
  invFun ν := ⟨oddHalfSet ν.val, Finset.mem_powerset.mpr fun a ha ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    have ⟨⟨k, hk⟩, hle⟩ :=
        ν.property.2 i (Finset.mem_range.mp hi); exact Finset.mem_range.mpr (by omega)⟩
  left_inv A := Subtype.ext <| by
    ext a; simp only [oddHalfSet, colLen_zero_oddStrictOfFinset, Finset.mem_image, Finset.mem_range]
    refine ⟨fun ⟨i, hi, heq⟩ ↦ ?_, fun ha ↦ ?_⟩
    · rw [← heq, rowLen_oddStrictOfFinset_of_lt A.val hi,
        show (2 * betaDescElem A.val ⟨i, hi⟩ + 1) / 2 = betaDescElem A.val ⟨i, hi⟩ by omega]
      exact betaDescElem_mem A.val ⟨i, hi⟩
    · obtain ⟨k, rfl⟩ : a ∈ Set.range (A.val.orderEmbOfFin rfl) := by
        rwa [Finset.range_orderEmbOfFin]
      refine ⟨(Fin.rev k).val, (Fin.rev k).isLt, ?_⟩
      rw [rowLen_oddStrictOfFinset_of_lt A.val (Fin.rev k).isLt]
      simp only [Fin.eta, betaDescElem_apply, Fin.rev_rev]; omega
  right_inv ν := Subtype.ext (oddStrictOfFinset_oddHalfSet ν.property.1 fun i hi ↦
      (ν.property.2 i hi).1)

/-- **Sylvester's self-conjugate / distinct-odd-part bijection**: weight-preserving equivalence
between self-conjugate Young diagrams with at most `L` rows and strict Young diagrams into odd parts
bounded above by `2 * L - 1`. -/
def selfConjBoundedEquivOddDistinct (L : ℕ) :
    {μ : YoungDiagram // μ.transpose = μ ∧ μ.colLen 0 ≤ L} ≃
      {ν : YoungDiagram // ν.IsStrictPartition ∧
        ∀ i < ν.colLen 0, Odd (ν.rowLen i) ∧ (ν.rowLen i : ℤ) ≤ 2 * (L : ℤ) - 1} :=
  (selfConjBoundedEquivPowerset L).trans (powersetRangeEquivOddDistinct L)

@[simp, grind =] theorem card_selfConjBoundedEquivOddDistinct (L : ℕ)
    (μ : {μ : YoungDiagram // μ.transpose = μ ∧ μ.colLen 0 ≤ L}) :
    (selfConjBoundedEquivOddDistinct L μ).val.card = μ.val.card := by
  rw [selfConjBoundedEquivOddDistinct, Equiv.trans_apply, card_eq_sum_odd L μ]
  exact card_oddStrictOfFinset _

@[simp, grind =] theorem card_selfConjBoundedEquivOddDistinct_symm (L : ℕ)
    (ν : {ν : YoungDiagram // ν.IsStrictPartition ∧
      ∀ i < ν.colLen 0, Odd (ν.rowLen i) ∧ (ν.rowLen i : ℤ) ≤ 2 * (L : ℤ) - 1}) :
    ((selfConjBoundedEquivOddDistinct L).symm ν).val.card = ν.val.card := by
  have h := card_selfConjBoundedEquivOddDistinct L ((selfConjBoundedEquivOddDistinct L).symm ν)
  rw [Equiv.apply_symm_apply] at h; exact h.symm

/-- Finite-type instance on strict Young diagrams into odd parts at most `2 * L - 1`. -/
instance instFintypeOddDistinctBounded (L : ℕ) :
    Fintype {ν : YoungDiagram // ν.IsStrictPartition ∧
      ∀ i < ν.colLen 0, Odd (ν.rowLen i) ∧ (ν.rowLen i : ℤ) ≤ 2 * (L : ℤ) - 1} :=
  Fintype.ofEquiv _ (selfConjBoundedEquivOddDistinct L)

/-- For `1 ≤ L`, the integer bound `∀ i < ν.colLen 0, (ν.rowLen i : ℤ) ≤ 2 * (L : ℤ) - 1` is
equivalent to the natural-number top-row bound `ν.rowLen 0 ≤ 2 * L - 1`. -/
theorem forall_rowLen_le_two_mul_sub_one_iff {L : ℕ} (hL : 1 ≤ L) (ν : YoungDiagram) :
    (∀ i < ν.colLen 0, (ν.rowLen i : ℤ) ≤ 2 * (L : ℤ) - 1) ↔ ν.rowLen 0 ≤ 2 * L - 1 := by
  have hcast : ((2 * L - 1 : ℕ) : ℤ) = 2 * (L : ℤ) - 1 := by
    rw [Int.ofNat_sub (by omega : 1 ≤ 2 * L)]; push_cast; rfl
  rcases eq_or_ne ν ⊥ with rfl | hne; · simp
  have hpos : 0 < ν.colLen 0 := Nat.pos_of_ne_zero (mt colLen_zero_eq_zero_iff.mp hne)
  exact ⟨fun h ↦ Int.ofNat_le.mp (hcast.symm ▸ h 0 hpos),
    fun h i _ ↦ hcast ▸ Int.ofNat_le.mpr ((ν.rowLen_anti 0 i i.zero_le).trans h)⟩

private theorem sum_powerset_range_pow_odd {R : Type*} [CommRing R] (q : R) (L : ℕ) :
    ∑ A ∈ Finset.powerset (Finset.range L), q ^ (∑ a ∈ A, (2 * a + 1)) =
      TauCeti.qPochhammer (-q) (q ^ 2) L := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hnot : L ∉ Finset.range L := Finset.notMem_range_self
    have hdisj : Disjoint (Finset.powerset (Finset.range L))
        ((Finset.powerset (Finset.range L)).image (insert L)) :=
      Finset.disjoint_left.mpr fun B hB₁ hB₂ ↦ by
        obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hB₂
        exact hnot (Finset.mem_powerset.mp hB₁ (Finset.mem_insert_self L C))
    rw [Finset.range_add_one, Finset.powerset_insert, Finset.sum_union hdisj, ih,
      Finset.sum_image (fun A₁ h₁ A₂ h₂ heq ↦ Finset.insert_erase_invOn.2.injOn
        (fun hL ↦ hnot (Finset.mem_powerset.mp h₁ hL))
        (fun hL ↦ hnot (Finset.mem_powerset.mp h₂ hL)) heq)]
    have himg : ∑ A ∈ Finset.powerset (Finset.range L), q ^ (∑ a ∈ insert L A, (2 * a + 1)) =
        TauCeti.qPochhammer (-q) (q ^ 2) L * q ^ (2 * L + 1) := by
      rw [← ih, Finset.sum_mul]; exact Finset.sum_congr rfl fun A hA ↦ by
        rw [Finset.sum_insert (fun hL ↦ hnot (Finset.mem_powerset.mp hA hL)),
          add_comm (2 * L + 1), pow_add]
    rw [himg, TauCeti.qPochhammer_succ]; ring

/-- **Sylvester's self-conjugate generating polynomial**: over any commutative ring `R`, summing
`q ^ μ.1.card` over self-conjugate Young diagrams with `μ.colLen 0 ≤ L` yields
`TauCeti.qPochhammer (-q) (q ^ 2) L`. -/
theorem sum_pow_card_selfConjBounded {R : Type*} [CommRing R] (q : R) (L : ℕ) :
    ∑ μ : {μ : YoungDiagram // μ.transpose = μ ∧ μ.colLen 0 ≤ L}, q ^ μ.val.card =
      TauCeti.qPochhammer (-q) (q ^ 2) L := by
  rw [Fintype.sum_equiv (selfConjBoundedEquivPowerset L) _
    (fun A ↦ q ^ (∑ a ∈ A.val, (2 * a + 1))) (fun μ ↦ by rw [card_eq_sum_odd]),
    Finset.sum_coe_sort (Finset.powerset (Finset.range L)) (fun A ↦ q ^ (∑ a ∈ A, (2 * a + 1))),
    sum_powerset_range_pow_odd]

/-- **Distinct-odd-part generating polynomial**: over any commutative ring `R`, summing
`q ^ ν.1.card` over strict Young diagrams into odd parts at most `2 * L - 1` yields
`TauCeti.qPochhammer (-q) (q ^ 2) L`. -/
theorem sum_pow_card_oddDistinctBounded {R : Type*} [CommRing R] (q : R) (L : ℕ) :
    ∑ ν : {ν : YoungDiagram // ν.IsStrictPartition ∧
        ∀ i < ν.colLen 0, Odd (ν.rowLen i) ∧ (ν.rowLen i : ℤ) ≤ 2 * (L : ℤ) - 1},
      q ^ ν.val.card = TauCeti.qPochhammer (-q) (q ^ 2) L := by
  rw [← Fintype.sum_equiv (selfConjBoundedEquivOddDistinct L)
    (fun μ ↦ q ^ μ.val.card) (fun ν ↦ q ^ ν.val.card)
        (fun _ ↦ by simp), sum_pow_card_selfConjBounded]

/-- Unconditional `tsum` form of Sylvester's self-conjugate generating polynomial over any
topological commutative ring `R` (valid in particular for all `q : ℂ` with no norm bound). -/
theorem tsum_pow_card_selfConjBounded {R : Type*} [CommRing R] [TopologicalSpace R]
    (q : R) (L : ℕ) :
    (∑' μ : {μ : YoungDiagram // μ.transpose = μ ∧ μ.colLen 0 ≤ L}, q ^ μ.val.card) =
      TauCeti.qPochhammer (-q) (q ^ 2) L := by
  rw [tsum_fintype, sum_pow_card_selfConjBounded]

end YoungDiagram

namespace PowerSeries

/-- **Self-conjugate formal power series identity**: for `1 ≤ d` and `L : ℕ`, the formal power
series in `R⟦X⟧` enumerating self-conjugate Young diagrams with `μ.colLen 0 ≤ L` weighted by
`X ^ (d * μ.card)` equals `TauCeti.qPochhammer (-(X ^ d : R⟦X⟧)) (X ^ (2 * d)) L`. -/
theorem powerSeriesMk_selfConjBounded_eq_qPochhammer (R : Type*) [CommRing R] {d : ℕ}
    (hd : 1 ≤ d) (L : ℕ) : PowerSeries.mk (fun k ↦ if d ∣ k then (Nat.card {μ : YoungDiagram //
        μ.transpose = μ ∧ μ.colLen 0 ≤ L ∧ μ.card = k / d} : R) else 0) =
      TauCeti.qPochhammer (-(X ^ d : R⟦X⟧)) (X ^ (2 * d)) L := by
  have hsq : (X ^ d : R⟦X⟧) ^ 2 = X ^ (2 * d) := by ring
  rw [← hsq, ← YoungDiagram.sum_pow_card_selfConjBounded (X ^ d : R⟦X⟧) L,
    ← powerSeriesMk_natCard_fiber_eq_sum_X_pow
      (fun μ : {μ : YoungDiagram // μ.transpose = μ ∧ μ.colLen 0 ≤ L} ↦ μ.val.card) hd]
  ext k; simp only [coeff_mk]; split_ifs with hdk
  · congr 1; exact Nat.card_congr
      (⟨fun ⟨μ, h₁, h₂, h₃⟩ ↦ ⟨⟨μ, h₁, h₂⟩, h₃⟩, fun ⟨μ, h₃⟩ ↦ ⟨μ.val, μ.property.1, μ.property.2,
          h₃⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩ :
        {μ : YoungDiagram // μ.transpose = μ ∧ μ.colLen 0 ≤ L ∧ μ.card = k / d} ≃
          {μ : {μ : YoungDiagram // μ.transpose = μ ∧ μ.colLen 0 ≤ L} // μ.val.card = k / d})
  · rfl

end PowerSeries

/-! ### 5. Row-Multiplicity Euclidean Division Modulo $t$ and Periodic Cell Sums -/

namespace YoungDiagram

/-- Antitonicity of `i ↦ ν.rowLen (i / t)` on `Fin (t * ν.colLen 0)`. -/
theorem repeatRows_anti (t : ℕ) (ν : YoungDiagram) :
    Antitone (fun i : Fin (t * ν.colLen 0) ↦ ν.rowLen (i.val / t)) :=
  fun _ _ hij ↦ ν.rowLen_anti _ _ (Nat.div_le_div_right hij)

/-- **Row repetition** `t ⋆ ν` on a Young diagram `ν`: repeats each row of `ν` consecutively `t`
times (`⊥` when `t = 0`). -/
def repeatRows (t : ℕ) (ν : YoungDiagram) : YoungDiagram :=
  ofRowLensFin (fun i : Fin (t * ν.colLen 0) ↦ ν.rowLen (i.val / t)) (repeatRows_anti t ν)

/-- Unfolds `YoungDiagram.repeatRows`. -/
theorem repeatRows_def (t : ℕ) (ν : YoungDiagram) : repeatRows t ν =
    ofRowLensFin (fun i : Fin (t * ν.colLen 0) ↦ ν.rowLen (i.val / t)) (repeatRows_anti t ν) :=
  (rfl)

/-- Row lengths of `repeatRows t ν`: `0` when `t = 0`, and `ν.rowLen (i / t)` otherwise. -/
@[simp, grind =] theorem rowLen_repeatRows (t : ℕ) (ν : YoungDiagram) (i : ℕ) :
    (repeatRows t ν).rowLen i = if t = 0 then 0 else ν.rowLen (i / t) := by
  rw [repeatRows_def]; rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [ite_eq_left rfl]; exact rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)
  · rw [ite_eq_right ht.ne']; by_cases hi : i < t * ν.colLen 0
    · exact rowLen_ofRowLensFin _ _ ⟨i, hi⟩
    · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi),
        rowLen_eq_zero_iff.mpr ((Nat.le_div_iff_mul_le ht).mpr
          (by rw [mul_comm]; exact Nat.not_lt.mp hi))]

/-- For `1 ≤ t`, the top row length of `repeatRows t ν` equals `ν.rowLen 0`. -/
theorem rowLen_zero_repeatRows {t : ℕ} (ht : 1 ≤ t) (ν : YoungDiagram) :
    (repeatRows t ν).rowLen 0 = ν.rowLen 0 := by
  rw [rowLen_repeatRows, ite_eq_right (Nat.ne_of_gt ht), Nat.zero_div]

@[simp, grind =] theorem repeatRows_zero (ν : YoungDiagram) : repeatRows 0 ν = ⊥ :=
  rowLen_injective (funext fun i ↦ by simp)

@[simp, grind =] theorem repeatRows_one (ν : YoungDiagram) : repeatRows 1 ν = ν :=
  rowLen_injective (funext fun i ↦ by simp)

@[simp, grind =] theorem repeatRows_bot (t : ℕ) : repeatRows t ⊥ = ⊥ :=
  rowLen_injective (funext fun i ↦ by simp)

/-- Column lengths of `repeatRows t ν` scale by `t`. -/
@[simp, grind =] theorem colLen_repeatRows (t : ℕ) (ν : YoungDiagram) (j : ℕ) :
    (repeatRows t ν).colLen j = t * ν.colLen j := eq_of_forall_lt_iff fun i ↦ by
  rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen, rowLen_repeatRows]
  rcases Nat.eq_zero_or_pos t with rfl | ht; · simp
  rw [ite_eq_right ht.ne', ← mem_iff_lt_rowLen, mem_iff_lt_colLen, mul_comm,
    Nat.div_lt_iff_lt_mul ht]

/-- Total cell count of `repeatRows t ν`: `(repeatRows t ν).card = t * ν.card`. -/
@[simp, grind =] theorem card_repeatRows (t : ℕ) (ν : YoungDiagram) :
    (repeatRows t ν).card = t * ν.card := by
  rw [← card_transpose, ← card_transpose ν,
    card_eq_sum_range_rowLen (repeatRows t ν).transpose (by rw [colLen_transpose]),
    card_eq_sum_range_rowLen ν.transpose (by rw [colLen_transpose])]
  rcases Nat.eq_zero_or_pos t with rfl | ht; · simp
  rw [rowLen_zero_repeatRows ht, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [rowLen_transpose, rowLen_transpose, colLen_repeatRows]

/-- Row multiplicities of `repeatRows t ν` scale by `t` for every `m : ℕ`. -/
@[simp, grind =] theorem rowMult_repeatRows (t : ℕ) (ν : YoungDiagram) (m : ℕ) :
    (repeatRows t ν).rowMult m = t * ν.rowMult m := by
  rcases m with _ | k; · simp
  have hcol (μ : YoungDiagram) : μ.rowMult (k + 1) = μ.colLen k - μ.colLen (k + 1) := by
    simpa using (colLen_sub_colLen_add_eq_sum_rowMult μ k 1).symm
  rw [hcol, hcol, colLen_repeatRows, colLen_repeatRows, ← Nat.mul_sub_left_distrib]

/-- Predicate on a Young diagram `μ` asserting that every positive part size `m ≥ 1` has
multiplicity strictly less than `t`. -/
def IsBoundedRowMult (t : ℕ) (μ : YoungDiagram) : Prop := ∀ m ≥ 1, μ.rowMult m < t

/-- Unfolds `YoungDiagram.IsBoundedRowMult`. -/
theorem isBoundedRowMult_def (t : ℕ) (μ : YoungDiagram) :
    μ.IsBoundedRowMult t = (∀ m ≥ 1, μ.rowMult m < t) := (rfl)

@[simp, grind =] theorem isBoundedRowMult_iff {t : ℕ} {μ : YoungDiagram} :
    μ.IsBoundedRowMult t ↔ ∀ m ≥ 1, μ.rowMult m < t := Iff.rfl

/-- Constructive decidability of `YoungDiagram.IsBoundedRowMult`. -/
instance instDecidableIsBoundedRowMult (t : ℕ) (μ : YoungDiagram) :
    Decidable (μ.IsBoundedRowMult t) :=
  decidable_of_iff (0 < t ∧ ∀ m : Fin (μ.rowLen 0), μ.rowMult (m.val + 1) < t) <| by
    rw [isBoundedRowMult_iff]
    refine ⟨fun ⟨ht, hall⟩ m hm ↦ ?_, fun h ↦ ⟨(Nat.zero_le _).trans_lt (h 1 le_rfl),
      fun m ↦ h (m.val + 1) (Nat.succ_pos _)⟩⟩
    by_cases hle : m ≤ μ.rowLen 0
    · simpa [Nat.sub_add_cancel hm] using hall ⟨m - 1, by omega⟩
    · rw [rowMult_eq_zero_of_rowLen_zero_lt (Nat.not_le.mp hle)]; exact ht

/-- For `1 ≤ t`, the empty Young diagram `⊥` satisfies `IsBoundedRowMult t`. -/
theorem isBoundedRowMult_bot {t : ℕ} (ht : 1 ≤ t) : (⊥ : YoungDiagram).IsBoundedRowMult t :=
  fun _ _ ↦ by rw [rowMult_bot]; omega

/-- Positive non-vacuity witness for `YoungDiagram.IsBoundedRowMult` when `1 ≤ t`. -/
theorem exists_isBoundedRowMult {t : ℕ} (ht : 1 ≤ t) :
    ∃ μ : YoungDiagram, μ.IsBoundedRowMult t := ⟨⊥, isBoundedRowMult_bot ht⟩

private theorem rowMult_horizontal_of_pos {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (horizontal n).rowMult k = if k = n then 1 else 0 := by
  rw [rowMult_def, colLen_horizontal_of_lt hn, Finset.range_one]; split_ifs with hkn
  · subst hkn; rw [Finset.filter_true_of_mem (fun i hi ↦ by simp [Finset.mem_singleton.mp hi]),
      Finset.card_singleton]
  · rw [Finset.filter_false_of_mem (fun i hi ↦ by
      rw [Finset.mem_singleton.mp hi, rowLen_horizontal_zero]; exact Ne.symm hkn),
      Finset.card_empty]

/-- Negative witness: `repeatRows t (horizontal 1)` never satisfies `IsBoundedRowMult t`. -/
theorem not_isBoundedRowMult_repeatRows_horizontal_one (t : ℕ) :
    ¬ (repeatRows t (horizontal 1)).IsBoundedRowMult t := fun h ↦ by
  have h1 := h 1 le_rfl
  rw [rowMult_repeatRows, rowMult_horizontal_of_pos le_rfl 1, ite_eq_left rfl, mul_one] at h1
  exact lt_irrefl t h1

/-- Combined positive/negative witness: for `1 ≤ t`, `⊥` satisfies `IsBoundedRowMult t` whereas
`repeatRows t (horizontal 1)` does not. -/
theorem isBoundedRowMult_bot_and_not_repeatRows {t : ℕ} (ht : 1 ≤ t) :
    (⊥ : YoungDiagram).IsBoundedRowMult t ∧ ¬ (repeatRows t (horizontal 1)).IsBoundedRowMult t :=
  ⟨isBoundedRowMult_bot ht, not_isBoundedRowMult_repeatRows_horizontal_one t⟩

/-- Negative non-vacuity witness for `YoungDiagram.IsBoundedRowMult` for every `t : ℕ`. -/
theorem exists_not_isBoundedRowMult (t : ℕ) : ∃ μ : YoungDiagram, ¬ μ.IsBoundedRowMult t :=
  ⟨repeatRows t (horizontal 1), not_isBoundedRowMult_repeatRows_horizontal_one t⟩

private theorem rowLen_zero_le_iff_forall_rowMult_eq_zero {μ : YoungDiagram} {M : ℕ} :
    μ.rowLen 0 ≤ M ↔ ∀ m > M, μ.rowMult m = 0 := by
  refine ⟨fun h m hm ↦ rowMult_eq_zero_of_rowLen_zero_lt (h.trans_lt hm), fun h ↦ ?_⟩
  by_contra! hgt
  have hcol : 0 < μ.colLen 0 := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega))
  have hpos : 0 < μ.rowMult (μ.rowLen 0) := by
    rw [rowMult_def]; exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      hcol, rfl⟩⟩
  exact hpos.ne' (h (μ.rowLen 0) hgt)

/-- For all `t M : ℕ`, `{μ₂ : YoungDiagram // μ₂.rowLen 0 ≤ M ∧ μ₂.IsBoundedRowMult t}` is
finite. -/
instance instFiniteBoundedRowMult (t M : ℕ) :
    Finite {μ₂ : YoungDiagram // μ₂.rowLen 0 ≤ M ∧ μ₂.IsBoundedRowMult t} := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have : IsEmpty {μ₂ : YoungDiagram // μ₂.rowLen 0 ≤ M ∧ μ₂.IsBoundedRowMult 0} :=
      ⟨fun ⟨_, _, h⟩ ↦ Nat.not_lt_zero _ (h 1 le_rfl)⟩
    infer_instance
  · refine Finite.of_injective
      (fun μ₂ : {μ₂ : YoungDiagram // μ₂.rowLen 0 ≤ M ∧ μ₂.IsBoundedRowMult t} ↦
        (⟨μ₂.val, fitsInBox_iff.mpr ⟨?_, μ₂.property.1⟩⟩ : BoxDiagram (M * t) M))
      (fun _ _ h ↦ by have hv := congrArg Subtype.val h; exact Subtype.ext hv)
    have hsum := colLen_sub_colLen_add_eq_sum_rowMult μ₂.val 0 M
    rw [zero_add, show μ₂.val.colLen M =
        0 from Nat.eq_zero_of_not_pos fun hp ↦ (not_lt.mpr μ₂.property.1)
      (mem_iff_lt_rowLen.mp (μ₂.val.up_left_mem (Nat.zero_le 0) le_rfl (mem_iff_lt_colLen.mpr hp))),
      Nat.sub_zero] at hsum
    rw [hsum]
    calc ∑ d ∈ Finset.Icc 1 M, μ₂.val.rowMult (0 + d)
        ≤ ∑ _d ∈ Finset.Icc 1 M, t := Finset.sum_le_sum fun d hd ↦ by
          rw [zero_add]; exact (μ₂.property.2 d (Finset.mem_Icc.mp hd).1).le
      _ = M * t := by simp

private def ofRowMultBounded : ℕ → (ℕ → ℕ) → YoungDiagram
  | 0, _ => ⊥
  | M + 1, c => joinParts (repeatRows (c (M + 1)) (horizontal (M + 1))) (ofRowMultBounded M c)

private theorem rowMult_ofRowMultBounded (M : ℕ) (c : ℕ → ℕ) (k : ℕ) :
    (ofRowMultBounded M c).rowMult k = if 1 ≤ k ∧ k ≤ M then c k else 0 := by
  induction M with
  | zero => simp only [ofRowMultBounded, rowMult_bot]; split_ifs with hk <;> omega
  | succ M ih =>
    rw [ofRowMultBounded, rowMult_joinParts, rowMult_repeatRows,
      rowMult_horizontal_of_pos (Nat.succ_pos M), ih]
    by_cases hkeq : k = M + 1
    · subst hkeq; rw [ite_eq_left rfl, mul_one, ite_eq_right (fun h ↦ by omega),
        ite_eq_left ⟨by omega, le_rfl⟩, add_zero]
    · rw [ite_eq_right hkeq, mul_zero, zero_add]; by_cases hkM : 1 ≤ k ∧ k ≤ M
      · rw [ite_eq_left hkM, ite_eq_left ⟨hkM.1, by omega⟩]
      · rw [ite_eq_right hkM, ite_eq_right (fun h ↦ hkM ⟨h.1, by omega⟩)]

private theorem rowLen_zero_ofRowMultBounded_le (M : ℕ) (c : ℕ → ℕ) :
    (ofRowMultBounded M c).rowLen 0 ≤ M :=
  rowLen_zero_le_iff_forall_rowMult_eq_zero.mpr fun m hm ↦ by
    rw [rowMult_ofRowMultBounded, ite_eq_right (fun h ↦ by omega)]

/-- **Row-multiplicity Euclidean division bijection modulo $t$**: for `1 ≤ t` and `M : ℕ`,
decomposing each row multiplicity `μ.rowMult m = t * q_m + f_m` (`0 ≤ f_m < t`) defines an
equivalence onto pairs `(ν, μ₂)` with `μ₂.IsBoundedRowMult t` whose inverse sends `(ν, μ₂)` to
`joinParts (repeatRows t ν.1) μ₂.1`. -/
def rowMultDivModEquiv (t : ℕ) (ht : 1 ≤ t) (M : ℕ) :
    {μ : YoungDiagram // μ.rowLen 0 ≤ M} ≃
      {ν : YoungDiagram // ν.rowLen 0 ≤ M} ×
        {μ₂ : YoungDiagram // μ₂.rowLen 0 ≤ M ∧ μ₂.IsBoundedRowMult t} where
  toFun μ := (⟨ofRowMultBounded M
      (fun m ↦ μ.val.rowMult m / t), rowLen_zero_ofRowMultBounded_le M _⟩,
    ⟨ofRowMultBounded M (fun m ↦ μ.val.rowMult m % t), rowLen_zero_ofRowMultBounded_le M _,
      fun m _ ↦ by rw [rowMult_ofRowMultBounded]; split_ifs; exacts [Nat.mod_lt _ ht, ht]⟩)
  invFun p := ⟨joinParts (repeatRows t p.1.val) p.2.val,
    rowLen_zero_le_iff_forall_rowMult_eq_zero.mpr fun m hm ↦ by
      rw [rowMult_joinParts, rowMult_repeatRows,
        rowLen_zero_le_iff_forall_rowMult_eq_zero.mp p.1.property m hm,
        rowLen_zero_le_iff_forall_rowMult_eq_zero.mp p.2.property.1 m hm, mul_zero, add_zero]⟩
  left_inv μ := Subtype.ext <| eq_iff_forall_rowMult.mpr fun k ↦ by
    simp only [rowMult_joinParts, rowMult_repeatRows, rowMult_ofRowMultBounded]
    by_cases hk0 : k = 0; · subst hk0; simp
    by_cases hkM : k ≤ M
    · rw [ite_eq_left ⟨by omega, hkM⟩, ite_eq_left ⟨by omega, hkM⟩]
      exact Nat.div_add_mod (μ.val.rowMult k) t
    · rw [ite_eq_right (fun h ↦ hkM h.2), ite_eq_right (fun h ↦ hkM h.2), mul_zero, add_zero,
        rowLen_zero_le_iff_forall_rowMult_eq_zero.mp μ.property k (Nat.not_le.mp hkM)]
  right_inv := fun ⟨ν, μ₂⟩ ↦ Prod.ext
    (Subtype.ext <| eq_iff_forall_rowMult.mpr fun k ↦ by
      simp only [rowMult_ofRowMultBounded, rowMult_joinParts, rowMult_repeatRows]
      by_cases hk : 1 ≤ k ∧ k ≤ M
      · rw [ite_eq_left hk, Nat.mul_add_div ht, Nat.div_eq_of_lt (μ₂.property.2 k hk.1), add_zero]
      · rcases Nat.eq_zero_or_pos k with rfl | _; · simp
        rw [ite_eq_right hk, rowLen_zero_le_iff_forall_rowMult_eq_zero.mp ν.property k (by omega)])
    (Subtype.ext <| eq_iff_forall_rowMult.mpr fun k ↦ by
      simp only [rowMult_ofRowMultBounded, rowMult_joinParts, rowMult_repeatRows]
      by_cases hk : 1 ≤ k ∧ k ≤ M
      · rw [ite_eq_left hk, Nat.mul_add_mod, Nat.mod_eq_of_lt (μ₂.property.2 k hk.1)]
      · rcases Nat.eq_zero_or_pos k with rfl | _; · simp
        rw [ite_eq_right hk, rowLen_zero_le_iff_forall_rowMult_eq_zero.mp μ₂.property.1 k
            (by omega)])

@[simp, grind =] theorem rowMultDivModEquiv_symm_apply_val (t : ℕ) (ht : 1 ≤ t) (M : ℕ)
    (p : {ν : YoungDiagram // ν.rowLen 0 ≤ M} ×
      {μ₂ : YoungDiagram // μ₂.rowLen 0 ≤ M ∧ μ₂.IsBoundedRowMult t}) :
    ((rowMultDivModEquiv t ht M).symm p).val = joinParts (repeatRows t p.1.val) p.2.val := (rfl)

@[simp, grind =] theorem rowMult_fst_rowMultDivModEquiv (t : ℕ) (ht : 1 ≤ t) (M : ℕ)
    (μ : {μ : YoungDiagram // μ.rowLen 0 ≤ M}) (m : ℕ) :
    (rowMultDivModEquiv t ht M μ).1.val.rowMult m = μ.val.rowMult m / t := by
  change (ofRowMultBounded M (fun k ↦ μ.val.rowMult k / t)).rowMult m = _
  rw [rowMult_ofRowMultBounded]; split_ifs with hm; · rfl
  rcases Nat.eq_zero_or_pos m with rfl | hpos; · simp
  rw [rowLen_zero_le_iff_forall_rowMult_eq_zero.mp μ.property m (by omega), Nat.zero_div]

@[simp, grind =] theorem rowMult_snd_rowMultDivModEquiv (t : ℕ) (ht : 1 ≤ t) (M : ℕ)
    (μ : {μ : YoungDiagram // μ.rowLen 0 ≤ M}) (m : ℕ) :
    (rowMultDivModEquiv t ht M μ).2.val.rowMult m = μ.val.rowMult m % t := by
  change (ofRowMultBounded M (fun k ↦ μ.val.rowMult k % t)).rowMult m = _
  rw [rowMult_ofRowMultBounded]; split_ifs with hm; · rfl
  rcases Nat.eq_zero_or_pos m with rfl | hpos; · simp
  rw [rowLen_zero_le_iff_forall_rowMult_eq_zero.mp μ.property m (by omega), Nat.zero_mod]

/-- Under `rowMultDivModEquiv t ht M`, `μ.1.card = t * ν.1.card + μ₂.1.card`. -/
theorem card_eq_mul_card_add_card (t : ℕ) (ht : 1 ≤ t) (M : ℕ)
    (μ : {μ : YoungDiagram // μ.rowLen 0 ≤ M}) :
    μ.val.card =
      t * (rowMultDivModEquiv t ht M μ).1.val.card + (rowMultDivModEquiv t ht M μ).2.val.card := by
  conv_lhs => rw [← (rowMultDivModEquiv t ht M).symm_apply_apply μ]
  rw [rowMultDivModEquiv_symm_apply_val, card_joinParts, card_repeatRows]

/-- Under `rowMultDivModEquiv t ht M`, `μ.1.rowMult m = t * ν.1.rowMult m + μ₂.1.rowMult m`. -/
theorem rowMult_eq_mul_rowMult_add_rowMult (t : ℕ) (ht : 1 ≤ t) (M : ℕ)
    (μ : {μ : YoungDiagram // μ.rowLen 0 ≤ M}) (m : ℕ) :
    μ.val.rowMult m = t * (rowMultDivModEquiv t ht M μ).1.val.rowMult m +
      (rowMultDivModEquiv t ht M μ).2.val.rowMult m := by simp [Nat.div_add_mod]

private theorem insertRow_eq_joinParts_horizontal (μ : YoungDiagram) (m : ℕ) :
    μ.insertRow m = joinParts (horizontal m) μ := by
  ext ⟨i, j⟩
  simp only [mem_cells, mem_iff_lt_colLen, colLen_insertRow, colLen_joinParts, colLen_horizontal]
  split_ifs <;> omega

private theorem repeatRows_joinParts (t : ℕ) (ν₁ ν₂ : YoungDiagram) :
    repeatRows t (joinParts ν₁ ν₂) = joinParts (repeatRows t ν₁) (repeatRows t ν₂) :=
  eq_iff_forall_rowMult.mpr fun k ↦ by simp [Nat.mul_add]

private theorem sum_range_periodic_shift {A : Type*} [AddCommMonoid A] {t : ℕ} (ht : 1 ≤ t)
    {w : ℕ × ℕ → A} (hw : ∀ i j, w (i + t, j) = w (i, j)) (r₀ j : ℕ) :
    ∑ s ∈ Finset.range t, w (r₀ + s, j) = ∑ s ∈ Finset.range t, w (s, j) := by
  induction r₀ with
  | zero => simp
  | succ r₀ ih =>
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    rw [Finset.sum_range_succ, ← ih, Finset.sum_range_succ',
      show r₀ + 1 + u = r₀ + (u + 1) by omega, hw r₀ j]
    exact congrArg (· + w (r₀, j))
      (Finset.sum_congr rfl fun s _ ↦ by rw [show r₀ + 1 + s = r₀ + (s + 1) by omega])

private theorem sum_cells_joinParts_repeatRows_horizontal {A : Type*} [AddCommMonoid A] {t : ℕ}
    (ht : 1 ≤ t) (m : ℕ) (μ : YoungDiagram) {w : ℕ × ℕ → A}
    (hw : ∀ i j, w (i + t, j) = w (i, j)) :
    ∑ c ∈ (joinParts (repeatRows t (horizontal m)) μ).cells, w c =
      (∑ c ∈ μ.cells, w c) + ∑ j ∈ Finset.range m, ∑ s ∈ Finset.range t, w (s, j) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [show horizontal 0 = ⊥ from rowLen_injective (funext fun i ↦ by cases i <;> simp)]
  · let r₀ := μ.colLen m; let d := μ.colLen 0 - r₀
    set γ := joinParts (repeatRows t (horizontal m)) μ
    have hr₀N : r₀ ≤ μ.colLen 0 := μ.colLen_anti 0 m m.zero_le
    have hγ_col (j : ℕ) : γ.colLen j = (if j < m then t else 0) + μ.colLen j := by
      simp [γ, colLen_joinParts, colLen_repeatRows, colLen_horizontal]
    have hrow_top {i : ℕ} (hi : i < r₀) : γ.rowLen i = μ.rowLen i := eq_of_forall_lt_iff fun j ↦ by
      rw [← mem_iff_lt_rowLen, mem_iff_lt_colLen, hγ_col, ← mem_iff_lt_rowLen, mem_iff_lt_colLen]
      split_ifs with hjm; · have := μ.colLen_anti j m hjm.le; omega
      · omega
    have hrow_mid {s : ℕ} (hs : s < t) : γ.rowLen (r₀ + s) = m := eq_of_forall_lt_iff fun j ↦ by
      rw [← mem_iff_lt_rowLen, mem_iff_lt_colLen, hγ_col]
      split_ifs with hjm; · have := μ.colLen_anti j m hjm.le; omega
      · have : μ.colLen j ≤ r₀ := μ.colLen_anti m j (Nat.not_lt.mp hjm); omega
    have hrow_bot {k : ℕ} (hk : r₀ ≤ k) : γ.rowLen (k + t) = μ.rowLen k :=
      eq_of_forall_lt_iff fun j ↦ by
        rw [← mem_iff_lt_rowLen, mem_iff_lt_colLen, hγ_col, ← mem_iff_lt_rowLen, mem_iff_lt_colLen]
        split_ifs with hjm; · omega
        · have : μ.colLen j ≤ r₀ := μ.colLen_anti m j (Nat.not_lt.mp hjm); omega
    have hγN : γ.colLen 0 = r₀ + t + d := by rw [hγ_col 0, ite_eq_left hm]; dsimp [d]; omega
    have hμN : μ.colLen 0 = r₀ + d := by dsimp [d]; omega
    rw [γ.sum_cells_eq_sum_range_colLen_zero, hγN, Finset.sum_range_add, Finset.sum_range_add,
      μ.sum_cells_eq_sum_range_colLen_zero, hμN, Finset.sum_range_add]
    have htop_eq : ∑ i ∈ Finset.range r₀, ∑ j ∈ Finset.range (γ.rowLen i), w (i, j) =
        ∑ i ∈ Finset.range r₀, ∑ j ∈ Finset.range (μ.rowLen i), w (i, j) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hrow_top (Finset.mem_range.mp hi)]
    have hbot_eq : ∑ x ∈ Finset.range d, ∑ j ∈ Finset.range (γ.rowLen (r₀ + t + x)),
          w (r₀ + t + x, j) =
        ∑ x ∈ Finset.range d, ∑ j ∈ Finset.range (μ.rowLen (r₀ + x)), w (r₀ + x, j) :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [show r₀ + t + x = (r₀ + x) + t by omega, hrow_bot (Nat.le_add_right r₀ x)]
        exact Finset.sum_congr rfl fun j _ ↦ hw (r₀ + x) j
    have hmid_eq : ∑ s ∈ Finset.range t, ∑ j ∈ Finset.range (γ.rowLen (r₀ + s)), w (r₀ + s, j) =
        ∑ j ∈ Finset.range m, ∑ s ∈ Finset.range t, w (s, j) := by
      rw [Finset.sum_congr rfl fun s hs ↦ by rw [hrow_mid (Finset.mem_range.mp hs)],
        Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ sum_range_periodic_shift ht hw r₀ j
    rw [htop_eq, hmid_eq, hbot_eq]; abel

/-- **Row-$t$-periodic cell-sum decomposition**: for any additive commutative monoid `A`, `1 ≤ t`,
Young diagrams `ν μ₂`, and row-periodic weight `w : ℕ × ℕ → A` satisfying
`∀ i j, w (i + t, j) = w (i, j)`, adjoining `repeatRows t ν` to `μ₂` adds
`∑ k ∈ Finset.range (ν.colLen 0), ∑ j ∈ Finset.range (ν.rowLen k), ∑ s ∈ Finset.range t, w (s, j)`
to `∑ c ∈ μ₂.cells, w c`. -/
theorem sum_cells_joinParts_repeatRows_of_periodic {A : Type*} [AddCommMonoid A] {t : ℕ}
    (ht : 1 ≤ t) (ν μ₂ : YoungDiagram) (w : ℕ × ℕ → A) (hw : ∀ i j, w (i + t, j) = w (i, j)) :
    ∑ c ∈ (joinParts (repeatRows t ν) μ₂).cells, w c =
      (∑ c ∈ μ₂.cells, w c) + ∑ k ∈ Finset.range (ν.colLen 0),
        ∑ j ∈ Finset.range (ν.rowLen k), ∑ s ∈ Finset.range t, w (s, j) := by
  suffices ∀ n (ν : YoungDiagram), ν.colLen 0 = n →
      ∑ c ∈ (joinParts (repeatRows t ν) μ₂).cells, w c =
        (∑ c ∈ μ₂.cells, w c) + ∑ k ∈ Finset.range n,
          ∑ j ∈ Finset.range (ν.rowLen k), ∑ s ∈ Finset.range t, w (s, j) from
    this (ν.colLen 0) ν rfl
  intro n; induction n with
  | zero => intro ν hν; rw [colLen_zero_eq_zero_iff.mp hν]; simp
  | succ n ih =>
    intro ν hν
    have herase_col : ν.eraseFirstRow.colLen 0 = n := by rw [colLen_eraseFirstRow, hν]; omega
    have hdecomp : ν = joinParts (horizontal (ν.rowLen 0)) ν.eraseFirstRow := by
      rw [← insertRow_eq_joinParts_horizontal, insertRow_eraseFirstRow]
    calc ∑ c ∈ (joinParts (repeatRows t ν) μ₂).cells, w c
        = ∑ c ∈ (joinParts (repeatRows t (horizontal (ν.rowLen 0)))
            (joinParts (repeatRows t ν.eraseFirstRow) μ₂)).cells, w c := by
          conv_lhs => rw [hdecomp]; rw [repeatRows_joinParts, joinParts_assoc]
      _ = (∑ c ∈ (joinParts (repeatRows t ν.eraseFirstRow) μ₂).cells, w c) +
            ∑ j ∈ Finset.range (ν.rowLen 0), ∑ s ∈ Finset.range t, w (s, j) :=
          sum_cells_joinParts_repeatRows_horizontal ht (ν.rowLen 0) _ hw
      _ = (∑ c ∈ μ₂.cells, w c) + ((∑ k ∈ Finset.range n,
            ∑ j ∈ Finset.range (ν.rowLen (k + 1)), ∑ s ∈ Finset.range t, w (s, j)) +
            ∑ j ∈ Finset.range (ν.rowLen 0), ∑ s ∈ Finset.range t, w (s, j)) := by
          rw [ih ν.eraseFirstRow herase_col, add_assoc]; simp only [rowLen_eraseFirstRow]
      _ = (∑ c ∈ μ₂.cells, w c) + ∑ k ∈ Finset.range (n + 1),
            ∑ j ∈ Finset.range (ν.rowLen k), ∑ s ∈ Finset.range t, w (s, j) := by
          rw [Finset.sum_range_succ']

/-- **Content-residue shift under `repeatRows t ν`**: for `1 ≤ t` and any residue `i < t`,
adjoining `repeatRows t ν` to `μ₂` increases the count of cells `c` with
`((c.2 : ℤ) - (c.1 : ℤ)) % (t : ℤ) = (i : ℤ)` by `ν.card`. -/
theorem card_filter_cells_content_mod_joinParts_repeatRows {t : ℕ} (ht : 1 ≤ t) {i : ℕ}
    (hi : i < t) (ν μ₂ : YoungDiagram) :
    ((joinParts (repeatRows t ν) μ₂).cells.filter
        fun c ↦ ((c.2 : ℤ) - (c.1 : ℤ)) % (t : ℤ) = (i : ℤ)).card =
      (μ₂.cells.filter fun c ↦ ((c.2 : ℤ) - (c.1 : ℤ)) % (t : ℤ) = (i : ℤ)).card + ν.card := by
  let w : ℕ × ℕ → ℕ := fun c ↦ if ((c.2 : ℤ) - (c.1 : ℤ)) % (t : ℤ) = (i : ℤ) then 1 else 0
  have hw : ∀ r j, w (r + t, j) = w (r, j) := fun r j ↦ by
    dsimp only [w]; rw [show (j : ℤ) - ((r + t : ℕ) : ℤ) = ((j : ℤ) - (r : ℤ)) + (-1 : ℤ) * (t : ℤ)
      by push_cast; ring, Int.add_mul_emod_self_right]
  have hunit (j : ℕ) : ∑ s ∈ Finset.range t, w (s, j) = 1 := by
    let s₀ : ℕ := (((j : ℤ) - (i : ℤ)) % (t : ℤ)).toNat
    have ht0 : (0 : ℤ) < (t : ℤ) := by omega
    have hs₀_lt : s₀ < t := by have := Int.emod_lt_of_pos ((j : ℤ) - (i : ℤ)) ht0; omega
    rw [Finset.sum_eq_single s₀]
    · dsimp only [w]; refine ite_eq_left_iff.mpr fun hne ↦ absurd ?_ hne
      have hdiv := Int.mul_ediv_add_emod ((j : ℤ) - (i : ℤ)) (t : ℤ)
      have hs₀_cast : (s₀ : ℤ) = ((j : ℤ) - (i : ℤ)) % (t : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ ht0.ne')
      rw [show (j : ℤ) - (s₀ : ℤ) = (i : ℤ) + (t : ℤ) * (((j : ℤ) - (i : ℤ)) / (t : ℤ)) by
        linarith, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg i) (by omega)]
    · intro s hs hne; dsimp only [w]; refine ite_eq_right_iff.mpr fun heq ↦ absurd ?_ hne
      have hs_lt : s < t := Finset.mem_range.mp hs
      obtain ⟨q, hq⟩ : (t : ℤ) ∣ ((j : ℤ) - (s : ℤ)) - (i : ℤ) := Int.dvd_iff_emod_eq_zero.mpr
        (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
          (heq.trans (Int.emod_eq_of_lt (Int.natCast_nonneg i) (by omega)).symm))
      have h1 : ((j : ℤ) - (i : ℤ)) % (t : ℤ) = (s : ℤ) := by
        rw [show (j : ℤ) - (i : ℤ) = (s : ℤ) + (((j : ℤ) - (s : ℤ)) - (i : ℤ)) by ring, hq,
          Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg s) (by omega)]
      omega
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr hs₀_lt) hnot
  have hsum := sum_cells_joinParts_repeatRows_of_periodic ht ν μ₂ w hw; simp_rw [hunit] at hsum
  simp only [w, Finset.sum_boole, Nat.cast_id, Finset.sum_const, Finset.card_range, smul_eq_mul,
    mul_one, ← card_eq_sum_range_rowLen ν le_rfl] at hsum
  exact hsum

end YoungDiagram

end
