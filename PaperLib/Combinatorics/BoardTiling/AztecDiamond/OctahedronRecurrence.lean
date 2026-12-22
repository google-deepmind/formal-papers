module

public import PaperLib.Combinatorics.BoardTiling.AztecDiamond.PyramidStatistics
public import PaperLib.Combinatorics.BoardTiling.AztecDiamond.SchroederColumnProfile

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Ring

/-!
# Coupled 4-Color Octahedron Recurrence for Aztec Diamond Pyramids

This module bridges the non-intersecting Large Schröder column profiles of
`Combinatorics.SchroederColumnHeights` with the 4-color graded Aztec diamond pyramid partitions of
`Combinatorics.AztecPyramidPartition`, identifies the normalized Large Schröder Hankel determinant
`Combinatorics.normSchroederHankel` with the 4-color Aztec diamond generating function
`Combinatorics.aztecGenFun4`, and transfers the field-level Hankel octahedron recurrence to the
universal coupled 4-color and 2-color octahedron recurrences over any commutative semiring.

## Main declarations

* `Combinatorics.columnProfileAztecEquiv`: explicit equivalence between
  `SchroederColumnHeights k` and `AztecPyramidPartition k`.
* `Combinatorics.stoneWeight_columnProfileAztecEquiv`: exact matching of
  `SchroederColumnHeights.stoneWeight` with the 4-color stone-count monomial of the corresponding
  `AztecPyramidPartition k`.
* `Combinatorics.sum_stoneWeight_eq_aztecGenFun4` and
  `Combinatorics.normSchroederHankel_eq_aztecGenFun4`: identification of the column-profile sum and
  normalized Large Schröder Hankel determinant with `aztecGenFun4`.
* `Combinatorics.aztecGenFun4_add_two_mul`, `Combinatorics.aztecGenFun4_octahedron`, and
  `Combinatorics.aztecGenFun2_octahedron`: universal coupled 4-color and 2-color octahedron
  recurrences for Aztec diamond pyramid generating functions over any commutative semiring.

## References

* Grace Zhang, *Stable Cluster Variables*, arXiv:1810.03699 (2018) (source licensed under CC BY
  4.0).
-/

public section

namespace Combinatorics

section ColumnProfileBijection

private lemma s_congr {k : ℕ} (P : SchroederColumnHeights k)
    {r₁ r₂ : Fin k} (hr : r₁.val = r₂.val)
    {a₁ : Fin (r₁.val + 1)} {a₂ : Fin (r₂.val + 1)} (ha : a₁.val = a₂.val) :
    P.s r₁ a₁ = P.s r₂ a₂ := by
  obtain rfl : r₁ = r₂ := Fin.ext hr
  obtain rfl : a₁ = a₂ := Fin.ext ha
  rfl

private lemma t_congr {k : ℕ} (P : SchroederColumnHeights k)
    {r₁ r₂ : Fin k} (hr : r₁.val = r₂.val)
    {a₁ : Fin (r₁.val + 1)} {a₂ : Fin (r₂.val + 1)} (ha : a₁.val = a₂.val) :
    P.t r₁ a₁ = P.t r₂ a₂ := by
  obtain rfl : r₁ = r₂ := Fin.ext hr
  obtain rfl : a₁ = a₂ := Fin.ext ha
  rfl

private def toSimplexEven {k : ℕ} (P : SchroederColumnHeights k) :
    Finset (SimplexEvenStone k) :=
  Finset.univ.filter fun t ↦
    t.val.2.2 < P.s ⟨k - 1 - t.val.1, by have := t.property; omega⟩
      ⟨k - 1 - t.val.1 - t.val.2.1, by dsimp only; have := t.property; omega⟩

private def toSimplexOdd {k : ℕ} (P : SchroederColumnHeights k) :
    Finset (SimplexOddStone k) :=
  Finset.univ.filter fun t ↦
    t.val.2.2 < P.t ⟨k - 1 - t.val.1, by have := t.property; omega⟩
      ⟨k - 1 - t.val.1 - t.val.2.1, by dsimp only; have := t.property; omega⟩

private lemma isSimplexStable_toSimplex {k : ℕ} (P : SchroederColumnHeights k) :
    AztecPyramidPartition.IsSimplexStable (toSimplexEven P) (toSimplexOdd P) := by
  rw [AztecPyramidPartition.isSimplexStable_iff]
  refine ⟨fun i j q hY hmem ↦ ?_, fun i j q hX hmem ↦ ?_, fun i j q hX hmem ↦ ?_⟩
  · simp only [toSimplexOdd, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    simp only [toSimplexEven, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨lt_of_lt_of_le hmem (P.t_le_s _ _), ?_⟩
    let r₀ : Fin (k - 1) := ⟨k - 1 - (i + 1), by omega⟩
    let a₀ : Fin (r₀.val + 1) := ⟨k - 1 - (i + 1) - j, by dsimp only [r₀]; omega⟩
    have hinter := P.inter_mono r₀ a₀
    rw [t_congr P (r₂ := ⟨k - 1 - i, by omega⟩) (a₂ := ⟨k - 1 - i - j, by dsimp only; omega⟩)
      (by dsimp only [r₀]; omega) (by dsimp only [Fin.val_succ, a₀]; omega),
      s_congr P (r₂ := ⟨k - 1 - (i + 1), by omega⟩)
        (a₂ := ⟨k - 1 - (i + 1) - j, by dsimp only; omega⟩) rfl rfl] at hinter
    exact lt_of_lt_of_le hmem hinter
  · simp only [toSimplexEven, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    simp only [toSimplexOdd, Finset.mem_filter, Finset.mem_univ, true_and]
    let r : Fin k := ⟨k - 1 - i, by omega⟩
    let a₀ : Fin r.val := ⟨k - 1 - i - (j + 1), by dsimp only [r]; omega⟩
    have hintra := P.intra_mono r a₀
    have ha1 : a₀.castSucc.val = k - 1 - i - (j + 1) := rfl
    have ha2 : a₀.succ.val = k - 1 - i - j := by dsimp only [Fin.val_succ, a₀]; omega
    rw [s_congr P (r₂ := ⟨k - 1 - i, by omega⟩)
        (a₂ := ⟨k - 1 - i - (j + 1), by dsimp only; omega⟩) rfl ha1,
      t_congr P (r₂ := ⟨k - 1 - i, by omega⟩)
        (a₂ := ⟨k - 1 - i - j, by dsimp only; omega⟩) rfl ha2] at hintra
    exact lt_of_lt_of_le hmem hintra
  · simp only [toSimplexEven, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    simp only [toSimplexOdd, Finset.mem_filter, Finset.mem_univ, true_and]
    have hle := P.s_le_t_succ ⟨k - 1 - i, by omega⟩
      ⟨k - 1 - i - j, by dsimp only; omega⟩
    omega

private lemma lt_card_range_filter_of_down {n : ℕ} (p : ℕ → Prop) [DecidablePred p]
    (hdown : ∀ q, q + 1 < n → p (q + 1) → p q) {q : ℕ} (hq : q < n) :
    q < ((Finset.range n).filter p).card ↔ p q := by
  have hmono : ∀ d a, a + d < n → p (a + d) → p a := by
    intro d
    induction d with
    | zero => intro a _ ha; simpa using ha
    | succ d ih =>
      intro a had hpa
      exact ih a (by omega) (hdown (a + d) (by omega) (by simpa [Nat.add_assoc] using hpa))
  constructor
  · intro hlt
    by_contra hnp
    have hsub : (Finset.range n).filter p ⊆ Finset.range q := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_range] at hx
      rw [Finset.mem_range]
      by_contra hqx
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hqx)
      exact hnp (hmono d q hx.1 hx.2)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    omega
  · intro hpq
    have hsub : Finset.range (q + 1) ⊆ (Finset.range n).filter p := by
      intro x hx
      rw [Finset.mem_range] at hx
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ hx)
      exact hmono d x (by omega) (hd ▸ hpq)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    omega

private def ofSimplexS {k : ℕ} (X : Finset (SimplexEvenStone k))
    (r : Fin k) (a : Fin (r.val + 1)) : ℕ :=
  ((Finset.range (a.val + 1)).filter fun q ↦
    if h : (k - 1 - r.val) + (r.val - a.val) + q + 1 ≤ k then
      (⟨(k - 1 - r.val, r.val - a.val, q), h⟩ : SimplexEvenStone k) ∈ X
    else False).card

private def ofSimplexT {k : ℕ} (Y : Finset (SimplexOddStone k))
    (r : Fin k) (a : Fin (r.val + 1)) : ℕ :=
  ((Finset.range a.val).filter fun q ↦
    if h : (k - 1 - r.val) + (r.val - a.val) + q + 2 ≤ k then
      (⟨(k - 1 - r.val, r.val - a.val, q), h⟩ : SimplexOddStone k) ∈ Y
    else False).card

private lemma lt_ofSimplexS_iff {k : ℕ} {X : Finset (SimplexEvenStone k)}
    {Y : Finset (SimplexOddStone k)} (hXY : AztecPyramidPartition.IsSimplexStable X Y)
    (r : Fin k) (a : Fin (r.val + 1)) {q : ℕ} (hq : q < a.val + 1) :
    q < ofSimplexS X r a ↔
      (⟨(k - 1 - r.val, r.val - a.val, q), by dsimp only; have := r.isLt; have := a.isLt; omega⟩ :
        SimplexEvenStone k) ∈ X := by
  have hst := (AztecPyramidPartition.isSimplexStable_iff X Y).mp hXY
  have hdown : ∀ m, m + 1 < a.val + 1 →
      (if h : (k - 1 - r.val) + (r.val - a.val) + (m + 1) + 1 ≤ k then
        (⟨(k - 1 - r.val, r.val - a.val, m + 1), h⟩ : SimplexEvenStone k) ∈ X else False) →
      (if h : (k - 1 - r.val) + (r.val - a.val) + m + 1 ≤ k then
        (⟨(k - 1 - r.val, r.val - a.val, m), h⟩ : SimplexEvenStone k) ∈ X else False) := by
    intro m hm hmem
    have hb1 : (k - 1 - r.val) + (r.val - a.val) + (m + 1) + 1 ≤ k := by
      have := r.isLt; have := a.isLt; omega
    have hb0 : (k - 1 - r.val) + (r.val - a.val) + m + 2 ≤ k := by omega
    rw [dite_eq_left hb1] at hmem
    rw [dite_eq_left (by omega)]
    exact (hst.1 (k - 1 - r.val) (r.val - a.val) m hb0 (hst.2.2 _ _ _ hb1 hmem)).1
  rw [ofSimplexS, lt_card_range_filter_of_down _ hdown hq,
    dite_eq_left (by have := r.isLt; have := a.isLt; omega)]

private lemma lt_ofSimplexT_iff {k : ℕ} {X : Finset (SimplexEvenStone k)}
    {Y : Finset (SimplexOddStone k)} (hXY : AztecPyramidPartition.IsSimplexStable X Y)
    (r : Fin k) (a : Fin (r.val + 1)) {q : ℕ} (hq : q < a.val) :
    q < ofSimplexT Y r a ↔
      (⟨(k - 1 - r.val, r.val - a.val, q), by dsimp only; have := r.isLt; have := a.isLt; omega⟩ :
        SimplexOddStone k) ∈ Y := by
  have hst := (AztecPyramidPartition.isSimplexStable_iff X Y).mp hXY
  have hdown : ∀ m, m + 1 < a.val →
      (if h : (k - 1 - r.val) + (r.val - a.val) + (m + 1) + 2 ≤ k then
        (⟨(k - 1 - r.val, r.val - a.val, m + 1), h⟩ : SimplexOddStone k) ∈ Y else False) →
      (if h : (k - 1 - r.val) + (r.val - a.val) + m + 2 ≤ k then
        (⟨(k - 1 - r.val, r.val - a.val, m), h⟩ : SimplexOddStone k) ∈ Y else False) := by
    intro m hm hmem
    have hb1 : (k - 1 - r.val) + (r.val - a.val) + (m + 1) + 2 ≤ k := by
      have := r.isLt; have := a.isLt; omega
    have hb0 : (k - 1 - r.val) + (r.val - a.val) + (m + 1) + 1 ≤ k := by omega
    rw [dite_eq_left hb1] at hmem
    rw [dite_eq_left (by omega)]
    exact hst.2.2 _ _ _ hb0 (hst.1 (k - 1 - r.val) (r.val - a.val) (m + 1) hb1 hmem).1
  rw [ofSimplexT, lt_card_range_filter_of_down _ hdown hq,
    dite_eq_left (by have := r.isLt; have := a.isLt; omega)]

private def ofSimplexProfile {k : ℕ}
    (p : { p : Finset (SimplexEvenStone k) × Finset (SimplexOddStone k) //
      AztecPyramidPartition.IsSimplexStable p.1 p.2 }) : SchroederColumnHeights k :=
  have hst := (AztecPyramidPartition.isSimplexStable_iff p.val.1 p.val.2).mp p.property
  have hs_le : ∀ r a, ofSimplexS p.val.1 r a ≤ a.val + 1 := fun r a ↦
    (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  have ht_le : ∀ r a, ofSimplexT p.val.2 r a ≤ a.val := fun r a ↦
    (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  { s := ofSimplexS p.val.1
    t := ofSimplexT p.val.2
    s_le := hs_le
    t_le := ht_le
    t_le_s := by
      intro r a
      rcases Nat.eq_zero_or_pos (ofSimplexT p.val.2 r a) with h0 | hpos
      · omega
      · have ht := ht_le r a
        have hq : ofSimplexT p.val.2 r a - 1 < a.val := by omega
        have hY := (lt_ofSimplexT_iff p.property r a hq).mp (by omega)
        have hX := (hst.1 _ _ _ (by have := r.isLt; have := a.isLt; omega) hY).1
        have hlt := (lt_ofSimplexS_iff p.property r a (by omega)).mpr hX
        omega
    s_le_t_succ := by
      intro r a
      rcases le_or_gt (ofSimplexS p.val.1 r a) 1 with h1 | hgt
      · omega
      · have hs := hs_le r a
        have hq : ofSimplexS p.val.1 r a - 1 < a.val + 1 := by omega
        have hX := (lt_ofSimplexS_iff p.property r a hq).mp (by omega)
        have hX' : (⟨(k - 1 - r.val, r.val - a.val, (ofSimplexS p.val.1 r a - 2) + 1),
            by dsimp only; have := r.isLt; have := a.isLt; omega⟩ :
            SimplexEvenStone k) ∈ p.val.1 := by
          convert hX using 1
          exact SimplexEvenStone.ext (Prod.ext rfl (Prod.ext rfl (by dsimp only; omega)))
        have hY := hst.2.2 _ _ _ (by have := r.isLt; have := a.isLt; omega) hX'
        have hlt := (lt_ofSimplexT_iff p.property r a (by omega)).mpr hY
        omega
    intra_mono := by
      intro r a
      rcases Nat.eq_zero_or_pos (ofSimplexS p.val.1 r a.castSucc) with h0 | hpos
      · omega
      · have hs := hs_le r a.castSucc
        have hac : a.castSucc.val = a.val := Fin.val_castSucc a
        have has : a.succ.val = a.val + 1 := Fin.val_succ a
        have hq : ofSimplexS p.val.1 r a.castSucc - 1 < a.castSucc.val + 1 := by omega
        have hX := (lt_ofSimplexS_iff p.property r a.castSucc hq).mp (by omega)
        have hX' : (⟨(k - 1 - r.val, (r.val - a.succ.val) + 1, ofSimplexS p.val.1 r a.castSucc - 1),
            by dsimp only; have := r.isLt; have := a.isLt; omega⟩ :
            SimplexEvenStone k) ∈ p.val.1 := by
          convert hX using 1
          exact SimplexEvenStone.ext (Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl))
        have hY := hst.2.1 _ _ _ (by have := r.isLt; have := a.isLt; omega) hX'
        have hlt := (lt_ofSimplexT_iff p.property r a.succ (by omega)).mpr hY
        omega
    inter_mono := by
      intro r a
      rcases Nat.eq_zero_or_pos (ofSimplexT p.val.2 ⟨r.val + 1, by omega⟩ a.succ) with h0 | hpos
      · omega
      · have ht := ht_le ⟨r.val + 1, by omega⟩ a.succ
        have has : a.succ.val = a.val + 1 := Fin.val_succ a
        have hq : ofSimplexT p.val.2 ⟨r.val + 1, by omega⟩ a.succ - 1 < a.succ.val := by omega
        have hY := (lt_ofSimplexT_iff p.property ⟨r.val + 1, by omega⟩ a.succ hq).mp (by omega)
        have hX := (hst.1 _ _ _ (by dsimp only; have := r.isLt; have := a.isLt; omega) hY).2
        have hX' : (⟨(k - 1 - r.val, r.val - a.val,
            ofSimplexT p.val.2 ⟨r.val + 1, by omega⟩ a.succ - 1),
            by dsimp only; have := r.isLt; have := a.isLt; omega⟩ :
            SimplexEvenStone k) ∈ p.val.1 := by
          convert hX using 1
          exact SimplexEvenStone.ext (by ext <;> dsimp only <;> have := r.isLt <;> omega)
        have hlt :=
          (lt_ofSimplexS_iff p.property ⟨r.val, by omega⟩ a (by dsimp only; omega)).mpr hX'
        omega }

private def profileSimplexEquiv (k : ℕ) :
    SchroederColumnHeights k ≃
      { p : Finset (SimplexEvenStone k) × Finset (SimplexOddStone k) //
        AztecPyramidPartition.IsSimplexStable p.1 p.2 } where
  toFun P := ⟨(toSimplexEven P, toSimplexOdd P), isSimplexStable_toSimplex P⟩
  invFun := ofSimplexProfile
  left_inv P := by
    ext r a
    · change ofSimplexS (toSimplexEven P) r a = P.s r a
      rw [ofSimplexS]
      have hfil : ((Finset.range (a.val + 1)).filter fun q ↦
          if h : (k - 1 - r.val) + (r.val - a.val) + q + 1 ≤ k then
            (⟨(k - 1 - r.val, r.val - a.val, q), h⟩ : SimplexEvenStone k) ∈ toSimplexEven P
          else False) = Finset.range (P.s r a) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_range, toSimplexEven, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hq, hmem⟩
          have hb : (k - 1 - r.val) + (r.val - a.val) + q + 1 ≤ k := by
            have := r.isLt; have := a.isLt; omega
          rw [dite_eq_left hb] at hmem
          rwa [s_congr P (r₂ := r) (a₂ := a) (by dsimp only; have := r.isLt; omega)
            (by dsimp only; have := r.isLt; have := a.isLt; omega)] at hmem
        · intro hq
          have hs := P.s_le r a
          have hb : (k - 1 - r.val) + (r.val - a.val) + q + 1 ≤ k := by
            have := r.isLt; have := a.isLt; omega
          refine ⟨by omega, ?_⟩
          rw [dite_eq_left hb, s_congr P (r₂ := r) (a₂ := a) (by dsimp only; have := r.isLt; omega)
            (by dsimp only; have := r.isLt; have := a.isLt; omega)]
          exact hq
      rw [hfil, Finset.card_range]
    · change ofSimplexT (toSimplexOdd P) r a = P.t r a
      rw [ofSimplexT]
      have hfil : ((Finset.range a.val).filter fun q ↦
          if h : (k - 1 - r.val) + (r.val - a.val) + q + 2 ≤ k then
            (⟨(k - 1 - r.val, r.val - a.val, q), h⟩ : SimplexOddStone k) ∈ toSimplexOdd P
          else False) = Finset.range (P.t r a) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_range, toSimplexOdd, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hq, hmem⟩
          have hb : (k - 1 - r.val) + (r.val - a.val) + q + 2 ≤ k := by
            have := r.isLt; have := a.isLt; omega
          rw [dite_eq_left hb] at hmem
          rwa [t_congr P (r₂ := r) (a₂ := a) (by dsimp only; have := r.isLt; omega)
            (by dsimp only; have := r.isLt; have := a.isLt; omega)] at hmem
        · intro hq
          have ht := P.t_le r a
          have hb : (k - 1 - r.val) + (r.val - a.val) + q + 2 ≤ k := by
            have := r.isLt; have := a.isLt; omega
          refine ⟨by omega, ?_⟩
          rw [dite_eq_left hb, t_congr P (r₂ := r) (a₂ := a) (by dsimp only; have := r.isLt; omega)
            (by dsimp only; have := r.isLt; have := a.isLt; omega)]
          exact hq
      rw [hfil, Finset.card_range]
  right_inv p := by
    ext t
    · simp only [toSimplexEven, Finset.mem_filter, Finset.mem_univ, true_and]
      have ht := t.property
      change t.val.2.2 < ofSimplexS p.val.1 ⟨k - 1 - t.val.1, by omega⟩
          ⟨k - 1 - t.val.1 - t.val.2.1, by dsimp only; omega⟩ ↔ t ∈ p.val.1
      rw [lt_ofSimplexS_iff p.property _ _ (by dsimp only; omega)]
      exact iff_of_eq (congrArg (· ∈ p.val.1)
        (SimplexEvenStone.ext (by ext <;> dsimp only <;> omega)))
    · simp only [toSimplexOdd, Finset.mem_filter, Finset.mem_univ, true_and]
      have ht := t.property
      change t.val.2.2 < ofSimplexT p.val.2 ⟨k - 1 - t.val.1, by omega⟩
          ⟨k - 1 - t.val.1 - t.val.2.1, by dsimp only; omega⟩ ↔ t ∈ p.val.2
      rw [lt_ofSimplexT_iff p.property _ _ (by dsimp only; omega)]
      exact iff_of_eq (congrArg (· ∈ p.val.2)
        (SimplexOddStone.ext (by ext <;> dsimp only <;> omega)))

/-- Explicit equivalence between non-intersecting Large Schröder column profiles of order `k` and
stable partitions of the order-`k` Aztec diamond pyramid `AD_k`. -/
def columnProfileAztecEquiv (k : ℕ) :
    SchroederColumnHeights k ≃ AztecPyramidPartition k :=
  (profileSimplexEquiv k).trans (AztecPyramidPartition.simplexEquiv k).symm

end ColumnProfileBijection

section StoneWeightCorrespondence

private lemma sum_s_filter_card_eq_simplex {k : ℕ} (P : SchroederColumnHeights k)
    (qpred : ℕ → Prop) [DecidablePred qpred] :
    (∑ r : Fin k, ∑ a : Fin (r.val + 1),
      ((Finset.range (P.s r a)).filter fun q ↦ qpred (r.val - a.val + q)).card) =
      ((AztecPyramidPartition.simplexEquiv k (columnProfileAztecEquiv k P)).val.1.filter
        fun t ↦ qpred (heightOfSimplex t.val)).card := by
  have hsim : (AztecPyramidPartition.simplexEquiv k (columnProfileAztecEquiv k P)).val.1 =
      toSimplexEven P := by
    simp only [columnProfileAztecEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  rw [hsim]
  have hsig : (∑ r : Fin k, ∑ a : Fin (r.val + 1),
      ((Finset.range (P.s r a)).filter fun q ↦ qpred (r.val - a.val + q)).card) =
      ((Finset.univ : Finset (Σ r : Fin k, Fin (r.val + 1))).sigma fun ra ↦
        (Finset.range (P.s ra.1 ra.2)).filter fun q ↦ qpred (ra.1.val - ra.2.val + q)).card := by
    rw [Finset.card_sigma, Fintype.sum_sigma]
  rw [hsig]
  refine Finset.card_bij
    (fun x hx ↦
      ⟨(k - 1 - x.1.1.val, x.1.1.val - x.1.2.val, x.2), by
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, Finset.mem_range,
          true_and] at hx
        dsimp only
        have hr := x.1.1.isLt; have ha := x.1.2.isLt; have hs := P.s_le x.1.1 x.1.2
        omega⟩)
    ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, Finset.mem_range,
      true_and] at hx
    simp only [Finset.mem_filter, toSimplexEven, Finset.mem_univ, true_and,
      heightOfSimplex_def]
    have hr := x.1.1.isLt; have ha := x.1.2.isLt
    refine ⟨?_, ?_⟩
    · rw [s_congr P (r₂ := x.1.1) (a₂ := x.1.2) (by dsimp only; omega) (by dsimp only; omega)]
      exact hx.1
    · exact hx.2
  · intro x₁ _ x₂ _ heq
    rcases x₁ with ⟨⟨r₁, a₁⟩, q₁⟩
    rcases x₂ with ⟨⟨r₂, a₂⟩, q₂⟩
    have h1 := congrArg (fun t : SimplexEvenStone k ↦ t.val.1) heq
    have h2 := congrArg (fun t : SimplexEvenStone k ↦ t.val.2.1) heq
    have h3 := congrArg (fun t : SimplexEvenStone k ↦ t.val.2.2) heq
    dsimp only at h1 h2 h3
    obtain rfl : r₁ = r₂ := Fin.ext (by have := r₁.isLt; have := r₂.isLt; omega)
    obtain rfl : a₁ = a₂ := Fin.ext (by have := a₁.isLt; have := a₂.isLt; omega)
    subst h3; rfl
  · intro t ht
    simp only [Finset.mem_filter, toSimplexEven, Finset.mem_univ, true_and,
      heightOfSimplex_def] at ht
    have htb := t.property
    let r : Fin k := ⟨k - 1 - t.val.1, by omega⟩
    let a : Fin (r.val + 1) := ⟨k - 1 - t.val.1 - t.val.2.1, by dsimp only [r]; omega⟩
    refine ⟨⟨⟨r, a⟩, t.val.2.2⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, Finset.mem_range,
        true_and]
      refine ⟨ht.1, ?_⟩
      convert ht.2 using 1; dsimp only [r, a]; omega
    · exact SimplexEvenStone.ext (by ext <;> dsimp only [r, a] <;> omega)

private lemma sum_t_filter_card_eq_simplex {k : ℕ} (P : SchroederColumnHeights k)
    (qpred : ℕ → Prop) [DecidablePred qpred] :
    (∑ r : Fin k, ∑ a : Fin (r.val + 1),
      ((Finset.range (P.t r a)).filter fun q ↦ qpred (r.val - a.val + q)).card) =
      ((AztecPyramidPartition.simplexEquiv k (columnProfileAztecEquiv k P)).val.2.filter
        fun t ↦ qpred (heightOfSimplex t.val)).card := by
  have hsim : (AztecPyramidPartition.simplexEquiv k (columnProfileAztecEquiv k P)).val.2 =
      toSimplexOdd P := by
    simp only [columnProfileAztecEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  rw [hsim]
  have hsig : (∑ r : Fin k, ∑ a : Fin (r.val + 1),
      ((Finset.range (P.t r a)).filter fun q ↦ qpred (r.val - a.val + q)).card) =
      ((Finset.univ : Finset (Σ r : Fin k, Fin (r.val + 1))).sigma fun ra ↦
        (Finset.range (P.t ra.1 ra.2)).filter fun q ↦ qpred (ra.1.val - ra.2.val + q)).card := by
    rw [Finset.card_sigma, Fintype.sum_sigma]
  rw [hsig]
  refine Finset.card_bij
    (fun x hx ↦
      ⟨(k - 1 - x.1.1.val, x.1.1.val - x.1.2.val, x.2), by
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, Finset.mem_range,
          true_and] at hx
        dsimp only
        have hr := x.1.1.isLt; have ha := x.1.2.isLt; have ht := P.t_le x.1.1 x.1.2
        omega⟩)
    ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, Finset.mem_range,
      true_and] at hx
    simp only [Finset.mem_filter, toSimplexOdd, Finset.mem_univ, true_and,
      heightOfSimplex_def]
    have hr := x.1.1.isLt; have ha := x.1.2.isLt
    refine ⟨?_, ?_⟩
    · rw [t_congr P (r₂ := x.1.1) (a₂ := x.1.2) (by dsimp only; omega) (by dsimp only; omega)]
      exact hx.1
    · exact hx.2
  · intro x₁ _ x₂ _ heq
    rcases x₁ with ⟨⟨r₁, a₁⟩, q₁⟩
    rcases x₂ with ⟨⟨r₂, a₂⟩, q₂⟩
    have h1 := congrArg (fun t : SimplexOddStone k ↦ t.val.1) heq
    have h2 := congrArg (fun t : SimplexOddStone k ↦ t.val.2.1) heq
    have h3 := congrArg (fun t : SimplexOddStone k ↦ t.val.2.2) heq
    dsimp only at h1 h2 h3
    obtain rfl : r₁ = r₂ := Fin.ext (by have := r₁.isLt; have := r₂.isLt; omega)
    obtain rfl : a₁ = a₂ := Fin.ext (by have := a₁.isLt; have := a₂.isLt; omega)
    subst h3; rfl
  · intro t ht
    simp only [Finset.mem_filter, toSimplexOdd, Finset.mem_univ, true_and,
      heightOfSimplex_def] at ht
    have htb := t.property
    let r : Fin k := ⟨k - 1 - t.val.1, by omega⟩
    let a : Fin (r.val + 1) := ⟨k - 1 - t.val.1 - t.val.2.1, by dsimp only [r]; omega⟩
    refine ⟨⟨⟨r, a⟩, t.val.2.2⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, Finset.mem_range,
        true_and]
      refine ⟨ht.1, ?_⟩
      convert ht.2 using 1; dsimp only [r, a]; omega
    · exact SimplexOddStone.ext (by ext <;> dsimp only [r, a] <;> omega)

/-- Exact 4-color monomial weight correspondence under `columnProfileAztecEquiv k`. -/
theorem stoneWeight_columnProfileAztecEquiv {R : Type*} [CommSemiring R] {k : ℕ}
    (P : SchroederColumnHeights k) (y₀ y₁ y₂ y₃ : R) :
    P.stoneWeight y₀ y₁ y₂ y₃ =
      y₀ ^ (columnProfileAztecEquiv k P).yellowRemovedCount *
        y₁ ^ (columnProfileAztecEquiv k P).whiteRemovedCount *
        y₂ ^ (columnProfileAztecEquiv k P).blueRemovedCount *
        y₃ ^ (columnProfileAztecEquiv k P).blackRemovedCount := by
  rw [P.stoneWeight_def]
  have hsplit : ∀ (m : ℕ) (f : ℕ → Prop) [DecidablePred f] (a b : R),
      (∏ q ∈ Finset.range m, if f q then a else b) =
        b ^ ((Finset.range m).filter fun q ↦ ¬ f q).card *
          a ^ ((Finset.range m).filter f).card := by
    intro m f _ a b
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, mul_comm]
  simp_rw [hsplit _ _ y₁ y₀, hsplit _ _ y₃ y₂, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  simp only [Nat.not_even_iff_odd]
  rw [sum_s_filter_card_eq_simplex P Odd, sum_s_filter_card_eq_simplex P Even,
    sum_t_filter_card_eq_simplex P Odd, sum_t_filter_card_eq_simplex P Even,
    ← AztecPyramidPartition.yellowRemovedCount_eq_card_simplex,
    ← AztecPyramidPartition.whiteRemovedCount_eq_card_simplex,
    ← AztecPyramidPartition.blueRemovedCount_eq_card_simplex,
    ← AztecPyramidPartition.blackRemovedCount_eq_card_simplex]
  ac_rfl

/-- Summing `SchroederColumnHeights.stoneWeight` over all profiles of order `k` yields the 4-color
Aztec diamond pyramid generating function `aztecGenFun4 k y₀ y₁ y₂ y₃`. -/
theorem sum_stoneWeight_eq_aztecGenFun4 {R : Type*} [CommSemiring R] (k : ℕ) (y₀ y₁ y₂ y₃ : R) :
    ∑ P : SchroederColumnHeights k, P.stoneWeight y₀ y₁ y₂ y₃ =
      aztecGenFun4 k y₀ y₁ y₂ y₃ := by
  rw [aztecGenFun4_def]
  exact Fintype.sum_equiv (columnProfileAztecEquiv k) _ _
    fun P ↦ stoneWeight_columnProfileAztecEquiv P y₀ y₁ y₂ y₃

/-- Identification of the normalized Large Schröder Hankel determinant `normSchroederHankel` with
the 4-color Aztec diamond pyramid generating function `aztecGenFun4` over any field when all four
color parameters are nonzero. -/
theorem normSchroederHankel_eq_aztecGenFun4 {F : Type*} [Field F] {y₀ y₁ y₂ y₃ : F}
    (hy₀ : y₀ ≠ 0) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hy₃ : y₃ ≠ 0) (k : ℕ) :
    normSchroederHankel y₀ y₁ y₂ y₃ k = aztecGenFun4 k y₀ y₁ y₂ y₃ :=
  (normSchroederHankel_eq_sum_columnProfile hy₀ hy₁ hy₂ hy₃ k).trans
    (sum_stoneWeight_eq_aztecGenFun4 k y₀ y₁ y₂ y₃)

end StoneWeightCorrespondence

section OctahedronRecurrence

/-- **Coupled 4-color octahedron recurrence** (addition-by-2 index form) for `aztecGenFun4` over
any commutative semiring `R`. -/
theorem aztecGenFun4_add_two_mul {R : Type*} [CommSemiring R] (m : ℕ) (y₀ y₁ y₂ y₃ : R) :
    aztecGenFun4 (m + 2) y₀ y₁ y₂ y₃ * aztecGenFun4 m y₀ y₁ y₂ y₃ =
      (aztecGenFun4 (m + 1) y₀ y₁ y₂ y₃) ^ 2 +
        y₁ ^ (m + 2) * y₃ ^ (m + 1) * (aztecGenFun4 (m + 1) y₁ y₀ y₃ y₂) ^ 2 := by
  let A := MvPolynomial (Fin 4) ℤ
  let F := FractionRing A
  let x : Fin 4 → F := fun i ↦ algebraMap A F (MvPolynomial.X i)
  have hx : ∀ i : Fin 4, x i ≠ 0 := fun i h ↦
    MvPolynomial.X_ne_zero i (IsFractionRing.injective A F (by simpa [x] using h))
  have hoct := normSchroederHankel_add_two_mul (hx 0) (hx 1) (hx 2) (hx 3) m
  rw [normSchroederHankel_eq_aztecGenFun4 (hx 0) (hx 1) (hx 2) (hx 3),
    normSchroederHankel_eq_aztecGenFun4 (hx 0) (hx 1) (hx 2) (hx 3),
    normSchroederHankel_eq_aztecGenFun4 (hx 0) (hx 1) (hx 2) (hx 3),
    normSchroederHankel_eq_aztecGenFun4 (hx 1) (hx 0) (hx 3) (hx 2)] at hoct
  have hpolyZ :
      aztecGenFun4 (m + 2) (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
          (MvPolynomial.X 3) *
        aztecGenFun4 m (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
          (MvPolynomial.X 3) =
      (aztecGenFun4 (m + 1) (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
          (MvPolynomial.X 3)) ^ 2 +
        (MvPolynomial.X 1 : A) ^ (m + 2) * (MvPolynomial.X 3 : A) ^ (m + 1) *
          (aztecGenFun4 (m + 1) (MvPolynomial.X 1) (MvPolynomial.X 0) (MvPolynomial.X 3)
            (MvPolynomial.X 2)) ^ 2 := by
    apply IsFractionRing.injective A F
    simpa only [map_mul, map_add, map_pow, map_aztecGenFun4] using hoct
  have hpolyN :
      aztecGenFun4 (m + 2) (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
          (MvPolynomial.X 3) *
        aztecGenFun4 m (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
          (MvPolynomial.X 3) =
      (aztecGenFun4 (m + 1) (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
          (MvPolynomial.X 3)) ^ 2 +
        (MvPolynomial.X 1 : MvPolynomial (Fin 4) ℕ) ^ (m + 2) *
          (MvPolynomial.X 3 : MvPolynomial (Fin 4) ℕ) ^ (m + 1) *
          (aztecGenFun4 (m + 1) (MvPolynomial.X 1) (MvPolynomial.X 0) (MvPolynomial.X 3)
            (MvPolynomial.X 2)) ^ 2 := by
    apply MvPolynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
    simpa only [map_mul, map_add, map_pow, map_aztecGenFun4, MvPolynomial.map_X] using hpolyZ
  have heval := congrArg (MvPolynomial.eval₂Hom (Nat.castRingHom R) ![y₀, y₁, y₂, y₃]) hpolyN
  simpa only [map_mul, map_add, map_pow, map_aztecGenFun4, MvPolynomial.eval₂Hom_X',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using heval

/-- **Coupled 4-color octahedron recurrence** for `aztecGenFun4` over any commutative semiring
`R` and every `k ≥ 1`. -/
theorem aztecGenFun4_octahedron {R : Type*} [CommSemiring R] {k : ℕ} (hk : 1 ≤ k)
    (y₀ y₁ y₂ y₃ : R) :
    aztecGenFun4 (k + 1) y₀ y₁ y₂ y₃ * aztecGenFun4 (k - 1) y₀ y₁ y₂ y₃ =
      (aztecGenFun4 k y₀ y₁ y₂ y₃) ^ 2 +
        y₁ ^ (k + 1) * y₃ ^ k * (aztecGenFun4 k y₁ y₀ y₃ y₂) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa using aztecGenFun4_add_two_mul m y₀ y₁ y₂ y₃

/-- **2-color octahedron recurrence** for `aztecGenFun2` over any commutative semiring `R` and
every `k ≥ 1`. -/
theorem aztecGenFun2_octahedron {R : Type*} [CommSemiring R] {k : ℕ} (hk : 1 ≤ k)
    (y₀ y₁ : R) :
    aztecGenFun2 (k + 1) y₀ y₁ * aztecGenFun2 (k - 1) y₀ y₁ =
      (aztecGenFun2 k y₀ y₁) ^ 2 + y₀ ^ (k + 1) * y₁ ^ k * (aztecGenFun2 k y₀ y₁) ^ 2 := by
  simpa only [aztecGenFun4_fold] using aztecGenFun4_octahedron hk y₀ y₀ y₁ y₁

end OctahedronRecurrence

end Combinatorics
