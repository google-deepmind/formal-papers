module

public import PaperLib.NumberTheory.ContinuedFractions.SternBrocot.Tree
public import PaperLib.NumberTheory.ContinuedFractions.SternDiatomic.Matrix
public import PaperLib.NumberTheory.Farey.Sequence

/-!
# The Unit-Interval Farey–Stern–Brocot Tree

This module develops the restriction of the Stern–Brocot tree to $(0, 1) \cap \mathbb{Q}$,
generated recursively from the unit Farey bracket $((0, 1), (1, 1))$ and transported from the
positive-rational Stern–Brocot tree via the Cayley/Möbius shear map $(a, b) \mapsto (a, a + b)$
and $q \mapsto q / (1 + q)$.

## Main definitions

- **Cayley shear & unit brackets (`PaperLib.Int`)**: `PaperLib.Int.sternUnitMap`,
  `PaperLib.Int.unitSternBrocotInterval`, `PaperLib.Int.unitSternBrocotPair`.
- **Cayley isomorphism & unit bijection (`PaperLib.Rat`)**: `PaperLib.Rat.cayleyUnitEquiv`,
  `PaperLib.Rat.unitSternBrocotVal`, `PaperLib.Rat.unitSternBrocotEquiv`.
- **Level sets & unit tree (`PaperLib.Rat`)**: `PaperLib.Rat.unitSternBrocotLevel`,
  `PaperLib.Rat.unitSternBrocotSet`, `PaperLib.Rat.unitSternBrocotNewSet`,
  `PaperLib.Rat.unitSternBrocotGraph`, `PaperLib.Rat.unitSternBrocotGraphIso`,
  `PaperLib.Rat.unitSternBrocotLeftChild`, `PaperLib.Rat.unitSternBrocotRightChild`.

## Main results

- **Cayley shear & unit brackets (`PaperLib.Int`)**: `PaperLib.Int.sternUnitMap_injective`,
  `PaperLib.Int.areFareyNeighbors_sternUnitMap_iff`,
  `PaperLib.Int.unitSternBrocotInterval_eq_map_sternBrocotInterval`,
  `PaperLib.Int.unitSternBrocotInterval_eq_sternBrocotInterval_false`,
  `PaperLib.Int.unitSternBrocotInterval_eq_fareyIntervalAt`,
  `PaperLib.Int.isStandardFareyInterval_unitSternBrocotInterval`,
  `PaperLib.Int.unitSternBrocotPair_eq_sternUnitMap_sternBrocotPair`,
  `PaperLib.Int.isUnitReducedPair_unitSternBrocotPair`.
- **Stern row & `fusc` bridges (`PaperLib.Nat`)**:
  `PaperLib.Nat.unitSternBrocotInterval_eq_sternRowGen`,
  `PaperLib.Nat.unitSternBrocotPair_eq_sternRowGen`, `PaperLib.Nat.unitSternBrocotPair_eq_fusc`.
- **Unit bijection & depth bound (`PaperLib.Rat`)**:
  `PaperLib.Rat.unitSternBrocotVal_eq_cayleyUnitEquiv`,
  `PaperLib.Rat.reducedPair_unitSternBrocotVal`, `PaperLib.Rat.unitSternBrocotVal_injective`,
  `PaperLib.Rat.length_unitSternBrocotEquiv_symm_add_two_le`.
- **Level sets & Farey exhaustion (`PaperLib.Rat`)**:
  `PaperLib.Rat.areFareyNeighbors_unitSternBrocotLevel`,
  `PaperLib.Rat.isUnitReducedPair_unitSternBrocotLevel`, `PaperLib.Rat.unitSternBrocotSet_zero`,
  `PaperLib.Rat.unitSternBrocotSet_succ`, `PaperLib.Rat.disjoint_unitSternBrocotSet_newSet`,
  `PaperLib.Rat.card_unitSternBrocotNewSet`, `PaperLib.Rat.card_unitSternBrocotSet`,
  `PaperLib.Rat.mem_unitSternBrocotSet_iff`, `PaperLib.Rat.fareyFinset_subset_unitSternBrocotSet`,
  `PaperLib.Rat.iUnion_unitSternBrocotSet`.
- **Unit tree, children & closest ancestors (`PaperLib.Rat`)**:
  `PaperLib.Rat.isTree_unitSternBrocotGraph`, `PaperLib.Rat.unitSternBrocotGraph_adj_iff`,
  `PaperLib.Rat.isChild_unitSternBrocotLeftChild`,
  `PaperLib.Rat.isChild_unitSternBrocotRightChild`,
  `PaperLib.Rat.isAncestor_unitSternBrocotGraph_iff_suffix`,
  `PaperLib.Rat.unitSternBrocotLeftChild_eq_mediant_leftBracket`,
  `PaperLib.Rat.unitSternBrocotRightChild_eq_mediant_rightBracket`,
  `PaperLib.Rat.isAncestor_unitLeftBracket_closest`,
  `PaperLib.Rat.isAncestor_unitRightBracket_closest`,
  `PaperLib.Rat.unitSternBrocotGraph_adj_one_half_one_third`,
  `PaperLib.Rat.not_unitSternBrocotGraph_adj_one_half_one_fourth`.

## References

- M. Kesseböhmer and B. O. Stratmann, *A multifractal analysis for Stern-Brocot intervals,
  continued fractions and diophantine growth rates*, J. Reine Angew. Math. (2007),
  DOI `10.1515/crelle.2007.029`.
- B. Bates, M. Bunder, and K. Tognetti, *Linking the Calkin–Wilf and Stern–Brocot trees*,
  European J. Combin. **31** (2010), 1637–1661, DOI `10.1016/j.ejc.2010.04.002`.
- M. Lothaire, *Algebraic Combinatorics on Words*, Cambridge University Press, 2002,
  DOI `10.1017/cbo9781107326019`.
- J.-P. Allouche and J. Shallit, *Automatic Sequences*, Cambridge University Press, 2003,
  DOI `10.1017/cbo9780511546563`.
* Charles Alba, Nathan Hill, *The Farey Sequence, Stern-Brocot Tree and Euclid's Theorem*,
  arXiv:2011.06318 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Int

open _root_.Int

/-! ### Cayley Shear and Unit-Interval Farey Brackets -/

/-- The Cayley/Möbius additive shear homomorphism `(a, b) ↦ (a, a + b)` on `ℤ × ℤ`,
mapping `((0, 1), (1, 0))` to `((0, 1), (1, 1))`. -/
@[expose] def sternUnitMap : ℤ × ℤ →+ ℤ × ℤ where
  toFun u := (u.1, u.1 + u.2)
  map_zero' := by simp
  map_add' u v := by ext <;> simp; ring

@[simp, grind =] lemma sternUnitMap_apply (u : ℤ × ℤ) :
    sternUnitMap u = (u.1, u.1 + u.2) := rfl

lemma sternUnitMap_mk (a b : ℤ) : sternUnitMap (a, b) = (a, a + b) := rfl

/-- Injectivity of the Cayley shear map `PaperLib.Int.sternUnitMap`. -/
theorem sternUnitMap_injective : Function.Injective sternUnitMap := by
  intro u v huv
  simp only [sternUnitMap_apply, Prod.mk.injEq] at huv
  exact Prod.ext huv.1 (by omega)

/-- Preservation of `Int.AreFareyNeighbors` under `PaperLib.Int.sternUnitMap`. -/
@[grind =] theorem areFareyNeighbors_sternUnitMap_iff (u v : ℤ × ℤ) :
    AreFareyNeighbors (sternUnitMap u) (sternUnitMap v) ↔ AreFareyNeighbors u v := by
  simp only [areFareyNeighbors_iff, sternUnitMap_apply]
  constructor <;> intro h <;> linear_combination h

private lemma sternUnitMap_fareyMediant (u v : ℤ × ℤ) :
    sternUnitMap (fareyMediant u v) = fareyMediant (sternUnitMap u) (sternUnitMap v) := by
  ext <;> simp [fareyMediant_fst, fareyMediant_snd]; ring

/-- The unit-interval Stern–Brocot Farey bracket attached to a binary path `w : List Bool`
(starting from `[] ↦ unitFareyInterval = ((0, 1), (1, 1))`, where the head of `w` specifies the
deepest branch). -/
@[expose] def unitSternBrocotInterval : List Bool → (ℤ × ℤ) × (ℤ × ℤ)
  | [] => unitFareyInterval
  | b :: w => if b then fareyRightSubinterval (unitSternBrocotInterval w)
    else fareyLeftSubinterval (unitSternBrocotInterval w)

@[simp, grind =] lemma unitSternBrocotInterval_nil :
    unitSternBrocotInterval [] = unitFareyInterval := rfl

@[simp, grind =] lemma unitSternBrocotInterval_false_cons (w : List Bool) :
    unitSternBrocotInterval (false :: w) = fareyLeftSubinterval (unitSternBrocotInterval w) := rfl

@[simp, grind =] lemma unitSternBrocotInterval_true_cons (w : List Bool) :
    unitSternBrocotInterval (true :: w) = fareyRightSubinterval (unitSternBrocotInterval w) := rfl

lemma unitSternBrocotInterval_cons (b : Bool) (w : List Bool) :
    unitSternBrocotInterval (b :: w) = if b then fareyRightSubinterval (unitSternBrocotInterval w)
      else fareyLeftSubinterval (unitSternBrocotInterval w) := rfl

/-- Componentwise transport of `PaperLib.Int.sternBrocotInterval w` under
`PaperLib.Int.sternUnitMap` recovers `PaperLib.Int.unitSternBrocotInterval w`. -/
theorem unitSternBrocotInterval_eq_map_sternBrocotInterval (w : List Bool) :
    unitSternBrocotInterval w =
      (sternUnitMap (sternBrocotInterval w).1, sternUnitMap (sternBrocotInterval w).2) := by
  induction w with
  | nil => simp [posRatFareyInterval_fst, posRatFareyInterval_snd, unitFareyInterval_def]
  | cons b w ih =>
    cases b <;> simp only [unitSternBrocotInterval_false_cons, unitSternBrocotInterval_true_cons,
      sternBrocotInterval_false_cons, sternBrocotInterval_true_cons, ih,
      fareyLeftSubinterval_def, fareyRightSubinterval_def, sternUnitMap_fareyMediant]

/-- Identification of `PaperLib.Int.unitSternBrocotInterval w` with the left-at-root full
Stern–Brocot bracket `PaperLib.Int.sternBrocotInterval (w ++ [false])`. -/
theorem unitSternBrocotInterval_eq_sternBrocotInterval_false (w : List Bool) :
    unitSternBrocotInterval w = sternBrocotInterval (w ++ [false]) := by
  induction w with
  | nil => simp [unitFareyInterval_def, posRatFareyInterval_def, fareyLeftSubinterval_def,
      fareyMediant_mk]
  | cons b w ih => cases b <;> simp [ih]

/-- Identification of `PaperLib.Int.unitSternBrocotInterval w` with the dyadic Farey interval
`Int.fareyIntervalAt w.length (PaperLib.Nat.sternWordIdx w)`. -/
theorem unitSternBrocotInterval_eq_fareyIntervalAt (w : List Bool) :
    unitSternBrocotInterval w = fareyIntervalAt w.length (PaperLib.Nat.sternWordIdx w) := by
  induction w with
  | nil => simp
  | cons b w ih => cases b <;> simp [ih]

/-- Every unit-interval Stern–Brocot bracket `PaperLib.Int.unitSternBrocotInterval w` is a
standard Farey interval. -/
theorem isStandardFareyInterval_unitSternBrocotInterval (w : List Bool) :
    IsStandardFareyInterval (unitSternBrocotInterval w) := by
  rw [unitSternBrocotInterval_eq_fareyIntervalAt]
  exact isStandardFareyInterval_fareyIntervalAt w.length (PaperLib.Nat.sternWordIdx w)

lemma IsStandardFareyInterval.pairToRat_left_pos_lt_one_of_ne {J : (ℤ × ℤ) × (ℤ × ℤ)}
    (h : IsStandardFareyInterval J) (hne : J.1 ≠ (0, 1)) :
    0 < pairToRat J.1 ∧ pairToRat J.1 < 1 := by
  have h1 := h.left_isUnitReducedPair
  have hpos : 0 < J.1.1 := by
    rcases eq_or_lt_of_le h1.num_nonneg with h0 | hpos
    · have habs : J.1.2.natAbs = 1 := by simpa [← h0] using h1.gcd_eq_one
      have hd := h1.denom_pos; exact absurd (Prod.ext h0.symm (by omega)) hne
    · exact hpos
  exact ⟨div_pos (Int.cast_pos.mpr hpos) (Int.cast_pos.mpr h1.denom_pos),
    h.pairToRat_lt.trans_le h.right_isUnitReducedPair.pairToRat_le_one⟩

lemma IsStandardFareyInterval.pairToRat_right_pos_lt_one_of_ne {J : (ℤ × ℤ) × (ℤ × ℤ)}
    (h : IsStandardFareyInterval J) (hne : J.2 ≠ (1, 1)) :
    0 < pairToRat J.2 ∧ pairToRat J.2 < 1 := by
  have h2 := h.right_isUnitReducedPair
  have hlt : J.2.1 < J.2.2 := by
    rcases eq_or_lt_of_le h2.num_le_denom with heq | hlt
    · have habs : J.2.2.natAbs = 1 := by simpa [heq] using h2.gcd_eq_one
      have hd := h2.denom_pos; exact absurd (Prod.ext (by omega) (by omega)) hne
    · exact hlt
  refine ⟨h.left_isUnitReducedPair.pairToRat_nonneg.trans_lt h.pairToRat_lt, ?_⟩
  rw [pairToRat_def, div_lt_one (Int.cast_pos.mpr h2.denom_pos)]; exact Int.cast_lt.mpr hlt

/-- The reduced numerator-denominator pair of the unit-interval Stern–Brocot vertex at binary word
`w`, given by the Farey mediant of the endpoints of `PaperLib.Int.unitSternBrocotInterval w`. -/
@[expose] def unitSternBrocotPair (w : List Bool) : ℤ × ℤ :=
  fareyMediant (unitSternBrocotInterval w).1 (unitSternBrocotInterval w).2

lemma unitSternBrocotPair_def (w : List Bool) :
    unitSternBrocotPair w =
      fareyMediant (unitSternBrocotInterval w).1 (unitSternBrocotInterval w).2 := rfl

/-- Cayley shear formula relating `Int.unitSternBrocotPair w` to `Int.sternBrocotPair w`. -/
theorem unitSternBrocotPair_eq_sternUnitMap_sternBrocotPair (w : List Bool) :
    unitSternBrocotPair w = sternUnitMap (sternBrocotPair w) := by
  rw [unitSternBrocotPair_def, unitSternBrocotInterval_eq_map_sternBrocotInterval,
    ← sternUnitMap_fareyMediant, ← sternBrocotPair_def]

/-- Identification of `Int.unitSternBrocotPair w` with `Int.sternBrocotPair (w ++ [false])`. -/
theorem unitSternBrocotPair_eq_sternBrocotPair_false (w : List Bool) :
    unitSternBrocotPair w = sternBrocotPair (w ++ [false]) := by
  rw [unitSternBrocotPair_def, unitSternBrocotInterval_eq_sternBrocotInterval_false,
    ← sternBrocotPair_def]

/-- Every pair `Int.unitSternBrocotPair w` is a unit reduced pair. -/
theorem isUnitReducedPair_unitSternBrocotPair (w : List Bool) :
    IsUnitReducedPair (unitSternBrocotPair w) :=
  (isStandardFareyInterval_unitSternBrocotInterval w).mediant_isUnitReducedPair

lemma unitSternBrocotPair_fst_pos (w : List Bool) : 0 < (unitSternBrocotPair w).1 := by
  rw [unitSternBrocotPair_eq_sternUnitMap_sternBrocotPair, sternUnitMap_apply]
  exact sternBrocotPair_fst_pos w

lemma unitSternBrocotPair_snd_pos (w : List Bool) : 0 < (unitSternBrocotPair w).2 :=
  (isUnitReducedPair_unitSternBrocotPair w).denom_pos

lemma unitSternBrocotPair_fst_lt_snd (w : List Bool) :
    (unitSternBrocotPair w).1 < (unitSternBrocotPair w).2 := by
  rw [unitSternBrocotPair_eq_sternUnitMap_sternBrocotPair, sternUnitMap_apply]
  linarith [sternBrocotPair_snd_pos w]

/-- Coprimality $\gcd(a, b) = 1$ for every `Int.unitSternBrocotPair w`. -/
theorem gcd_unitSternBrocotPair_eq_one (w : List Bool) :
    (unitSternBrocotPair w).1.gcd (unitSternBrocotPair w).2 = 1 :=
  (isUnitReducedPair_unitSternBrocotPair w).gcd_eq_one

@[simp, grind =] lemma unitSternBrocotPair_nil : unitSternBrocotPair [] = (1, 2) := by
  simp [unitSternBrocotPair_def, fareyMediant_mk]

@[simp, grind =] lemma unitSternBrocotPair_singleton_false : unitSternBrocotPair [false] = (1, 3) :=
  by simp [unitSternBrocotPair_def, fareyMediant_mk]

@[simp, grind =] lemma unitSternBrocotPair_singleton_true : unitSternBrocotPair [true] = (2, 3) :=
  by simp [unitSternBrocotPair_def, fareyMediant_mk]

end PaperLib.Int

namespace PaperLib.Nat

/-! ### Binary Indexing, Generalized Stern Row, and `fusc` Bridges -/

/-- Reversing the big-endian `n`-bit binary word `PaperLib.sternBinaryWord n k` and taking
`sternWordIdx` recovers `k` for every `k < 2 ^ n`. -/
@[simp, grind =] theorem sternWordIdx_reverse_sternBinaryWord (n k : ℕ) (hk : k < 2 ^ n) :
    sternWordIdx (PaperLib.sternBinaryWord n k).reverse = k := by
  induction n generalizing k with
  | zero => simp at hk; simp [hk]
  | succ n ih =>
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have hm : m < 2 ^ n := by rw [pow_succ'] at hk; omega
      simp [PaperLib.sternBinaryWord_succ_two_mul, ih m hm]
    · have hm : m < 2 ^ n := by rw [pow_succ'] at hk; omega
      simp [PaperLib.sternBinaryWord_succ_two_mul_add_one, ih m hm]

/-- Identification of `PaperLib.Int.unitSternBrocotInterval w` with the consecutive pair of entries
of the generalized Stern row `PaperLib.sternRowGen ((0, 1) : ℤ × ℤ) (1, 1) w.length` at index
`sternWordIdx w`. -/
theorem unitSternBrocotInterval_eq_sternRowGen (w : List Bool)
    (hidx₁ : sternWordIdx w <
      (PaperLib.sternRowGen ((0, 1) : ℤ × ℤ) (1, 1) w.length).length := by
      rw [PaperLib.length_sternRowGen]
      exact Nat.lt_succ_of_lt (sternWordIdx_lt_two_pow _))
    (hidx₂ : sternWordIdx w + 1 <
      (PaperLib.sternRowGen ((0, 1) : ℤ × ℤ) (1, 1) w.length).length := by
      rw [PaperLib.length_sternRowGen]; have := sternWordIdx_lt_two_pow w; omega) :
    Int.unitSternBrocotInterval w =
      ((PaperLib.sternRowGen ((0, 1) : ℤ × ℤ) (1, 1) w.length)[sternWordIdx w]'hidx₁,
       (PaperLib.sternRowGen ((0, 1) : ℤ × ℤ) (1, 1) w.length)[sternWordIdx w + 1]'hidx₂) := by
  have hlt := sternWordIdx_lt_two_pow w
  have hmap : PaperLib.sternRowGen ((0, 1) : ℤ × ℤ) (1, 1) w.length =
      (PaperLib.sternRowGen ((0, 1) : ℤ × ℤ) (1, 0) w.length).map Int.sternUnitMap := by
    rw [PaperLib.map_sternRowGen_addMonoidHom]; simp
  rw [Int.unitSternBrocotInterval_eq_map_sternBrocotInterval,
    sternBrocotInterval_eq_sternRowGen w (by rw [PaperLib.length_sternRowGen]; omega)
      (by rw [PaperLib.length_sternRowGen]; omega)]
  simp only [hmap, List.getElem_map]

/-- Identification of `PaperLib.Int.unitSternBrocotPair w` with the odd-indexed entry
`(PaperLib.sternRowGen ((0, 1) : ℤ × ℤ) (1, 1) (w.length + 1))[2 * sternWordIdx w + 1]`. -/
theorem unitSternBrocotPair_eq_sternRowGen (w : List Bool)
    (hidx : 2 * sternWordIdx w + 1 <
      (PaperLib.sternRowGen ((0, 1) : ℤ × ℤ) (1, 1) (w.length + 1)).length := by
      rw [PaperLib.length_sternRowGen, pow_succ']
      have := sternWordIdx_lt_two_pow w; omega) :
    Int.unitSternBrocotPair w =
      (PaperLib.sternRowGen ((0, 1) : ℤ × ℤ) (1, 1) (w.length + 1))[2 * sternWordIdx w + 1]'hidx :=
  by
  have hlt := sternWordIdx_lt_two_pow w
  rw [Int.unitSternBrocotPair_def, Int.fareyMediant_def, unitSternBrocotInterval_eq_sternRowGen w
    (by rw [PaperLib.length_sternRowGen]; omega) (by rw [PaperLib.length_sternRowGen]; omega)]
  exact (PaperLib.sternRowGen_getElem_two_mul_add_one ((0, 1) : ℤ × ℤ) (1, 1) w.length
    (sternWordIdx w) hlt hidx).symm

/-- Explicit `PaperLib.Nat.fusc` formula for `PaperLib.Int.unitSternBrocotPair w`:
`PaperLib.Int.unitSternBrocotPair w = (PaperLib.Nat.fusc (2 * k + 1), PaperLib.Nat.fusc`
`(2 ^ (w.length + 1) + (2 * k + 1)))` where `k = PaperLib.Nat.sternWordIdx w`. -/
theorem unitSternBrocotPair_eq_fusc (w : List Bool) :
    Int.unitSternBrocotPair w =
      ((PaperLib.Nat.fusc (2 * sternWordIdx w + 1) : ℤ),
       (PaperLib.Nat.fusc (2 ^ (w.length + 1) + (2 * sternWordIdx w + 1)) : ℤ)) := by
  have hle : 2 * sternWordIdx w + 1 ≤ 2 ^ (w.length + 1) := by
    rw [pow_succ']; have := sternWordIdx_lt_two_pow w; omega
  rw [Int.unitSternBrocotPair_eq_sternUnitMap_sternBrocotPair, sternBrocotPair_eq_fusc w,
    Int.sternUnitMap_apply, Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  rw [← Nat.cast_add, add_comm, ← PaperLib.Nat.fusc_two_pow_add_eq hle]

end PaperLib.Nat

namespace PaperLib.Rat

open _root_.Rat

/-! ### Cayley Order Isomorphism and Unit-Interval Stern–Brocot Bijection -/

/-- The order-preserving Cayley/Möbius bijection `{q : ℚ // 0 < q} ≃o {r : ℚ // 0 < r ∧ r < 1}`
given by `q ↦ q / (1 + q)` with inverse `r ↦ r / (1 - r)`. -/
@[expose] def cayleyUnitEquiv : {q : ℚ // 0 < q} ≃o {r : ℚ // 0 < r ∧ r < 1} where
  toFun q := ⟨q.val / (1 + q.val), div_pos q.property (by linarith [q.property]),
    (div_lt_one (by linarith [q.property])).mpr (by linarith [q.property])⟩
  invFun r := ⟨r.val / (1 - r.val), div_pos r.property.1 (by linarith [r.property.2])⟩
  left_inv q := by
    ext; dsimp only
    have h1 : 1 + q.val ≠ 0 := by linarith [q.property]
    have h2 : 1 - q.val / (1 + q.val) = 1 / (1 + q.val) := by field_simp; ring
    rw [h2]; field_simp
  right_inv r := by
    ext; dsimp only
    have h1 : 1 - r.val ≠ 0 := by linarith [r.property.2]
    have h2 : 1 + r.val / (1 - r.val) = 1 / (1 - r.val) := by field_simp; ring
    rw [h2]; field_simp
  map_rel_iff' {q₁ q₂} := by
    change q₁.val / (1 + q₁.val) ≤ q₂.val / (1 + q₂.val) ↔ q₁.val ≤ q₂.val
    rw [div_le_div_iff₀ (by linarith [q₁.property]) (by linarith [q₂.property])]
    constructor <;> intro h <;> nlinarith

@[simp, grind =] lemma cayleyUnitEquiv_apply (q : {q : ℚ // 0 < q}) :
    (cayleyUnitEquiv q : ℚ) = q.val / (1 + q.val) := rfl

@[simp, grind =] lemma cayleyUnitEquiv_symm_apply (r : {r : ℚ // 0 < r ∧ r < 1}) :
    (cayleyUnitEquiv.symm r : ℚ) = r.val / (1 - r.val) := rfl

/-- Evaluation of a binary path `w : List Bool` at the corresponding rational in `(0, 1) ∩ ℚ`
in the unit-interval Stern–Brocot tree. -/
@[expose] def unitSternBrocotVal (w : List Bool) : {r : ℚ // 0 < r ∧ r < 1} :=
  ⟨Int.pairToRat (Int.unitSternBrocotPair w),
    ⟨div_pos (Int.cast_pos.mpr (Int.unitSternBrocotPair_fst_pos w))
        (Int.cast_pos.mpr (Int.unitSternBrocotPair_snd_pos w)),
      (div_lt_one (Int.cast_pos.mpr (Int.unitSternBrocotPair_snd_pos w))).mpr
        (Int.cast_lt.mpr (Int.unitSternBrocotPair_fst_lt_snd w))⟩⟩

lemma coe_unitSternBrocotVal (w : List Bool) :
    (unitSternBrocotVal w : ℚ) = Int.pairToRat (Int.unitSternBrocotPair w) := rfl

/-- Cayley transport identity `unitSternBrocotVal w = cayleyUnitEquiv (sternBrocotVal w)`. -/
theorem unitSternBrocotVal_eq_cayleyUnitEquiv (w : List Bool) :
    unitSternBrocotVal w = cayleyUnitEquiv (sternBrocotVal w) := by
  ext
  rw [coe_unitSternBrocotVal, Int.unitSternBrocotPair_eq_sternUnitMap_sternBrocotPair,
    Int.sternUnitMap_apply, Int.pairToRat_def, cayleyUnitEquiv_apply, coe_sternBrocotVal,
    Int.pairToRat_def]
  have hb : ((Int.sternBrocotPair w).2 : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (Int.sternBrocotPair_snd_pos w).ne'
  have hden : 1 + ((Int.sternBrocotPair w).1 : ℚ) / ((Int.sternBrocotPair w).2 : ℚ) =
      (((Int.sternBrocotPair w).1 : ℚ) + ((Int.sternBrocotPair w).2 : ℚ)) /
        ((Int.sternBrocotPair w).2 : ℚ) := by field_simp; ring
  rw [hden, div_div_div_cancel_right₀ hb]
  push_cast; rfl

/-- Canonical reduced pair of `PaperLib.Rat.unitSternBrocotVal w` equals
`PaperLib.Int.unitSternBrocotPair w`. -/
@[simp, grind =] theorem reducedPair_unitSternBrocotVal (w : List Bool) :
    (unitSternBrocotVal w).val.reducedPair = Int.unitSternBrocotPair w := by
  rw [coe_unitSternBrocotVal]
  exact (Int.isUnitReducedPair_unitSternBrocotPair w).reducedPair_pairToRat

@[simp, grind =] theorem num_unitSternBrocotVal (w : List Bool) :
    (unitSternBrocotVal w).val.num = (Int.unitSternBrocotPair w).1 := by
  simpa only [reducedPair_fst] using congrArg Prod.fst (reducedPair_unitSternBrocotVal w)

@[simp, grind =] theorem den_unitSternBrocotVal (w : List Bool) :
    ((unitSternBrocotVal w).val.den : ℤ) = (Int.unitSternBrocotPair w).2 := by
  simpa only [reducedPair_snd] using congrArg Prod.snd (reducedPair_unitSternBrocotVal w)

@[simp, grind =] lemma unitSternBrocotVal_nil : unitSternBrocotVal [] = ⟨1 / 2, by norm_num⟩ := by
  ext; simp [coe_unitSternBrocotVal, Int.pairToRat_def]

lemma unitSternBrocotVal_singleton_false : unitSternBrocotVal [false] = ⟨1 / 3, by norm_num⟩ := by
  ext; simp [coe_unitSternBrocotVal, Int.pairToRat_def]

lemma unitSternBrocotVal_singleton_true : unitSternBrocotVal [true] = ⟨2 / 3, by norm_num⟩ := by
  ext; simp [coe_unitSternBrocotVal, Int.pairToRat_def]

/-- Strict left subtree ordering in the unit-interval Stern–Brocot tree. -/
theorem unitSternBrocotVal_append_false_lt (p w : List Bool) :
    unitSternBrocotVal (p ++ false :: w) < unitSternBrocotVal w := by
  rw [unitSternBrocotVal_eq_cayleyUnitEquiv, unitSternBrocotVal_eq_cayleyUnitEquiv,
    OrderIso.lt_iff_lt]; exact sternBrocotVal_append_false_lt p w

/-- Strict right subtree ordering in the unit-interval Stern–Brocot tree. -/
theorem lt_unitSternBrocotVal_append_true (p w : List Bool) :
    unitSternBrocotVal w < unitSternBrocotVal (p ++ true :: w) := by
  rw [unitSternBrocotVal_eq_cayleyUnitEquiv, unitSternBrocotVal_eq_cayleyUnitEquiv,
    OrderIso.lt_iff_lt]; exact lt_sternBrocotVal_append_true p w

/-- Injectivity of the unit-interval Stern–Brocot evaluation map
`PaperLib.Rat.unitSternBrocotVal`. -/
theorem unitSternBrocotVal_injective : Function.Injective unitSternBrocotVal := by
  intro u v huv
  rw [unitSternBrocotVal_eq_cayleyUnitEquiv, unitSternBrocotVal_eq_cayleyUnitEquiv] at huv
  exact sternBrocotVal_injective (cayleyUnitEquiv.injective huv)

/-- Canonical unit-interval Stern–Brocot bijection `List Bool ≃ {r : ℚ // 0 < r ∧ r < 1}` between
finite binary words and rationals in `(0, 1)`. -/
@[expose] noncomputable def unitSternBrocotEquiv : List Bool ≃ {r : ℚ // 0 < r ∧ r < 1} :=
  sternBrocotEquiv.trans cayleyUnitEquiv.toEquiv

@[simp, grind =] lemma unitSternBrocotEquiv_apply (w : List Bool) :
    unitSternBrocotEquiv w = unitSternBrocotVal w := (unitSternBrocotVal_eq_cayleyUnitEquiv w).symm

@[simp, grind =] lemma unitSternBrocotEquiv_symm_apply_eq (r : {r : ℚ // 0 < r ∧ r < 1}) :
    unitSternBrocotVal (unitSternBrocotEquiv.symm r) = r := by
  rw [← unitSternBrocotEquiv_apply]; exact unitSternBrocotEquiv.apply_symm_apply r

@[simp, grind =] lemma unitSternBrocotEquiv_symm_unitSternBrocotVal (w : List Bool) :
    unitSternBrocotEquiv.symm (unitSternBrocotVal w) = w := by
  rw [← unitSternBrocotEquiv_apply]; exact unitSternBrocotEquiv.symm_apply_apply w

lemma unitSternBrocotEquiv_symm_eq (r : {r : ℚ // 0 < r ∧ r < 1}) :
    unitSternBrocotEquiv.symm r = sternBrocotEquiv.symm (cayleyUnitEquiv.symm r) := rfl

/-- Exact depth bound `(unitSternBrocotEquiv.symm r).length + 2 ≤ r.1.den` for
`r : {r : ℚ // 0 < r ∧ r < 1}`. -/
theorem length_unitSternBrocotEquiv_symm_add_two_le (r : {r : ℚ // 0 < r ∧ r < 1}) :
    (unitSternBrocotEquiv.symm r).length + 2 ≤ r.val.den := by
  set w := unitSternBrocotEquiv.symm r
  set q := cayleyUnitEquiv.symm r
  have hw_q : sternBrocotEquiv.symm q = w := rfl
  have hq_val : sternBrocotVal w = q := by rw [← hw_q, sternBrocotEquiv_symm_apply_eq]
  have hlenZ : (w.length : ℤ) + 2 ≤ (q.val.num.natAbs : ℤ) + (q.val.den : ℤ) := by
    exact_mod_cast length_sternBrocotEquiv_symm_add_two_le q
  rw [← hq_val, num_sternBrocotVal, den_sternBrocotVal,
    Int.natAbs_of_nonneg (Int.sternBrocotPair_fst_pos w).le] at hlenZ
  have hdenZ : (r.val.den : ℤ) = (Int.sternBrocotPair w).1 + (Int.sternBrocotPair w).2 := by
    rw [← unitSternBrocotEquiv_symm_apply_eq r, den_unitSternBrocotVal,
      Int.unitSternBrocotPair_eq_sternUnitMap_sternBrocotPair, Int.sternUnitMap_apply]
  exact_mod_cast hlenZ.trans_eq hdenZ.symm

/-! ### Level Sets, New Mediant Insertions, and Farey Exhaustion -/

/-- The `n`-th unit-interval Stern–Brocot level list
`PaperLib.sternRowGen ((0, 1) : ℤ × ℤ) (1, 1) n` of integer pairs in `[0, 1] ∩ ℚ`. -/
@[expose] def unitSternBrocotLevel (n : ℕ) : List (ℤ × ℤ) :=
  PaperLib.sternRowGen ((0, 1) : ℤ × ℤ) (1, 1) n

lemma unitSternBrocotLevel_def (n : ℕ) :
    unitSternBrocotLevel n = PaperLib.sternRowGen ((0, 1) : ℤ × ℤ) (1, 1) n := rfl

@[simp, grind =] lemma unitSternBrocotLevel_zero : unitSternBrocotLevel 0 = [(0, 1), (1, 1)] := rfl

@[simp, grind =] lemma unitSternBrocotLevel_succ (n : ℕ) :
    unitSternBrocotLevel (n + 1) = PaperLib.sternMediantStep (unitSternBrocotLevel n) := rfl

@[simp, grind =] lemma length_unitSternBrocotLevel (n : ℕ) :
    (unitSternBrocotLevel n).length = 2 ^ n + 1 :=
  PaperLib.length_sternRowGen ((0, 1) : ℤ × ℤ) (1, 1) n

private lemma unitSternBrocotLevel_getElem_two_mul (n k : ℕ) (hk : k ≤ 2 ^ n)
    (h1 : 2 * k < (unitSternBrocotLevel (n + 1)).length)
    (h2 : k < (unitSternBrocotLevel n).length := by rw [length_unitSternBrocotLevel]; omega) :
    (unitSternBrocotLevel (n + 1))[2 * k]'h1 = (unitSternBrocotLevel n)[k]'h2 :=
  PaperLib.sternRowGen_getElem_two_mul ((0, 1) : ℤ × ℤ) (1, 1) n k hk h1

private lemma unitSternBrocotLevel_getElem_two_mul_add_one (n k : ℕ) (hk : k < 2 ^ n)
    (h1 : 2 * k + 1 < (unitSternBrocotLevel (n + 1)).length)
    (h2 : k < (unitSternBrocotLevel n).length := by rw [length_unitSternBrocotLevel]; omega)
    (h3 : k + 1 < (unitSternBrocotLevel n).length := by rw [length_unitSternBrocotLevel]; omega) :
    (unitSternBrocotLevel (n + 1))[2 * k + 1]'h1 =
      (unitSternBrocotLevel n)[k]'h2 + (unitSternBrocotLevel n)[k + 1]'h3 :=
  PaperLib.sternRowGen_getElem_two_mul_add_one ((0, 1) : ℤ × ℤ) (1, 1) n k hk h1

private lemma unitSternBrocotLevel_invariant (n : ℕ) :
    (∀ (i : ℕ) (hi : i < (unitSternBrocotLevel n).length),
      Int.IsUnitReducedPair ((unitSternBrocotLevel n)[i]'hi)) ∧
    (∀ i < 2 ^ n, ∀ (hidx₁ : i < (unitSternBrocotLevel n).length)
      (hidx₂ : i + 1 < (unitSternBrocotLevel n).length),
      Int.AreFareyNeighbors ((unitSternBrocotLevel n)[i]'hidx₁)
        ((unitSternBrocotLevel n)[i + 1]'hidx₂)) := by
  induction n with
  | zero =>
    refine ⟨fun i hi ↦ ?_, fun i hi _ _ ↦ ?_⟩
    · simp only [unitSternBrocotLevel_zero, List.length_cons, List.length_nil] at hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact Int.isUnitReducedPair_zero_one
      · exact Int.isUnitReducedPair_one_one
    · have hi0 : i = 0 := by simp at hi; omega
      subst hi0; exact Int.areFareyNeighbors_zero_one_one_one
  | succ n ih =>
    rcases ih with ⟨ih_red, ih_adj⟩
    refine ⟨fun i hi ↦ ?_, fun i hi hidx₁ hidx₂ ↦ ?_⟩
    · have hlen : i < 2 ^ (n + 1) + 1 := by rwa [length_unitSternBrocotLevel] at hi
      rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
      · have hm : m ≤ 2 ^ n := by rw [pow_succ'] at hlen; omega
        rw [unitSternBrocotLevel_getElem_two_mul n m hm hi]
        exact ih_red m (by rw [length_unitSternBrocotLevel]; omega)
      · have hm : m < 2 ^ n := by rw [pow_succ'] at hlen; omega
        rw [unitSternBrocotLevel_getElem_two_mul_add_one n m hm hi]
        have hstd : Int.IsStandardFareyInterval
            ((unitSternBrocotLevel n)[m]'(by rw [length_unitSternBrocotLevel]; omega),
             (unitSternBrocotLevel n)[m + 1]'(by rw [length_unitSternBrocotLevel]; omega)) :=
          ⟨ih_red m _, ih_red (m + 1) _, ih_adj m hm _ _⟩
        simpa [Int.fareyMediant_def] using hstd.mediant_isUnitReducedPair
    · rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
      · have hm : m < 2 ^ n := by rw [pow_succ'] at hi; omega
        rw [unitSternBrocotLevel_getElem_two_mul n m hm.le hidx₁,
          unitSternBrocotLevel_getElem_two_mul_add_one n m hm hidx₂]
        exact (ih_adj m hm _ _).left_fareyMediant
      · have hm : m < 2 ^ n := by rw [pow_succ'] at hi; omega
        have harg : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
        have hstep₂ : (unitSternBrocotLevel (n + 1))[2 * m + 1 + 1]'hidx₂ =
            (unitSternBrocotLevel n)[m + 1]'(by rw [length_unitSternBrocotLevel]; omega) := by
          simp only [harg]; exact unitSternBrocotLevel_getElem_two_mul n (m + 1) (by omega) _
        rw [hstep₂, unitSternBrocotLevel_getElem_two_mul_add_one n m hm hidx₁]
        exact (ih_adj m hm _ _).fareyMediant_right

/-- Every entry of `Rat.unitSternBrocotLevel n` is a unit reduced pair. -/
theorem isUnitReducedPair_unitSternBrocotLevel {n : ℕ} {p : ℤ × ℤ}
    (hp : p ∈ unitSternBrocotLevel n) : Int.IsUnitReducedPair p := by
  rcases List.mem_iff_getElem.mp hp with ⟨i, hi, rfl⟩
  exact (unitSternBrocotLevel_invariant n).1 i hi

/-- Consecutive entries of `Rat.unitSternBrocotLevel n` are Farey neighbors. -/
theorem areFareyNeighbors_unitSternBrocotLevel (n i : ℕ) (hi : i < 2 ^ n)
    (hidx₁ : i < (unitSternBrocotLevel n).length := by rw [length_unitSternBrocotLevel]; omega)
    (hidx₂ : i + 1 < (unitSternBrocotLevel n).length := by
      rw [length_unitSternBrocotLevel]; omega) :
    Int.AreFareyNeighbors ((unitSternBrocotLevel n)[i]'hidx₁)
      ((unitSternBrocotLevel n)[i + 1]'hidx₂) :=
  (unitSternBrocotLevel_invariant n).2 i hi hidx₁ hidx₂

private lemma strictMono_unitSternBrocotLevel (n : ℕ) :
    StrictMono (fun i : Fin (2 ^ n + 1) ↦
      Int.pairToRat ((unitSternBrocotLevel n)[i.val]'(by
        rw [length_unitSternBrocotLevel]; omega))) := by
  rw [Fin.strictMono_iff_lt_succ]; intro i
  have h1 : Int.IsUnitReducedPair ((unitSternBrocotLevel n)[i.val]'(by
      rw [length_unitSternBrocotLevel]; omega)) :=
    isUnitReducedPair_unitSternBrocotLevel (List.getElem_mem _)
  have h2 : Int.IsUnitReducedPair ((unitSternBrocotLevel n)[i.val + 1]'(by
      rw [length_unitSternBrocotLevel]; omega)) :=
    isUnitReducedPair_unitSternBrocotLevel (List.getElem_mem _)
  exact Int.pairToRat_lt_of_areFareyNeighbors
    (areFareyNeighbors_unitSternBrocotLevel n i.val i.isLt) h1.denom_pos h2.denom_pos

/-- The `n`-th unit-interval Stern–Brocot level set `S_n ⊆ [0, 1] ∩ ℚ`. -/
@[expose] def unitSternBrocotSet (n : ℕ) : Finset ℚ :=
  ((unitSternBrocotLevel n).map Int.pairToRat).toFinset

lemma unitSternBrocotSet_def (n : ℕ) :
    unitSternBrocotSet n = ((unitSternBrocotLevel n).map Int.pairToRat).toFinset := rfl

/-- The set `S'_n ⊆ (0, 1) ∩ ℚ` of newly inserted mediants at level `n`. -/
@[expose] def unitSternBrocotNewSet (n : ℕ) : Finset ℚ :=
  (Finset.univ : Finset (Fin (2 ^ n))).image fun k ↦
    Int.pairToRat ((unitSternBrocotLevel (n + 1))[2 * k.val + 1]'(by
      rw [length_unitSternBrocotLevel, pow_succ']; omega))

lemma unitSternBrocotNewSet_def (n : ℕ) :
    unitSternBrocotNewSet n = (Finset.univ : Finset (Fin (2 ^ n))).image fun k ↦
      Int.pairToRat ((unitSternBrocotLevel (n + 1))[2 * k.val + 1]'(by
        rw [length_unitSternBrocotLevel, pow_succ']; omega)) := rfl

@[simp] theorem unitSternBrocotSet_zero : unitSternBrocotSet 0 = {0, 1} := by
  ext r; simp [unitSternBrocotSet_def, Int.pairToRat_def]

/-- Characterization of `Rat.unitSternBrocotNewSet n` via length-`n` binary words. -/
theorem mem_unitSternBrocotNewSet_iff {n : ℕ} {r : ℚ} :
    r ∈ unitSternBrocotNewSet n ↔
      ∃ w : List Bool, w.length = n ∧ (unitSternBrocotVal w : ℚ) = r := by
  rw [unitSternBrocotNewSet_def, Finset.mem_image]
  constructor
  · rintro ⟨k, -, rfl⟩
    refine ⟨(PaperLib.sternBinaryWord n k.val).reverse, by simp, ?_⟩
    have hlen : ((PaperLib.sternBinaryWord n k.val).reverse).length = n := by simp
    have hidx : 2 * Nat.sternWordIdx (PaperLib.sternBinaryWord n k.val).reverse + 1 <
        (PaperLib.sternRowGen ((0, 1) : ℤ × ℤ) (1, 1)
          ((PaperLib.sternBinaryWord n k.val).reverse.length + 1)).length := by
      rw [PaperLib.length_sternRowGen, pow_succ', hlen,
        Nat.sternWordIdx_reverse_sternBinaryWord n k.val k.isLt]; omega
    rw [coe_unitSternBrocotVal,
      Nat.unitSternBrocotPair_eq_sternRowGen (PaperLib.sternBinaryWord n k.val).reverse hidx]
    congr 1
    simp only [unitSternBrocotLevel_def, hlen,
      Nat.sternWordIdx_reverse_sternBinaryWord n k.val k.isLt]
  · rintro ⟨w, rfl, rfl⟩
    refine ⟨⟨Nat.sternWordIdx w, Nat.sternWordIdx_lt_two_pow w⟩, Finset.mem_univ _, ?_⟩
    have hidx : 2 * Nat.sternWordIdx w + 1 <
        (PaperLib.sternRowGen ((0, 1) : ℤ × ℤ) (1, 1) (w.length + 1)).length := by
      rw [PaperLib.length_sternRowGen, pow_succ']; have := Nat.sternWordIdx_lt_two_pow w; omega
    rw [coe_unitSternBrocotVal, Nat.unitSternBrocotPair_eq_sternRowGen w hidx]; rfl

/-- Inductive union decomposition `unitSternBrocotSet (n + 1) = unitSternBrocotSet n ∪
unitSternBrocotNewSet n`. -/
theorem unitSternBrocotSet_succ (n : ℕ) :
    unitSternBrocotSet (n + 1) = unitSternBrocotSet n ∪ unitSternBrocotNewSet n := by
  ext r
  simp only [unitSternBrocotSet_def, unitSternBrocotNewSet_def, Finset.mem_union,
    List.mem_toFinset, List.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases List.mem_iff_getElem.mp hp with ⟨m, hm, hp_eq⟩
    have hm' : m < 2 ^ (n + 1) + 1 := by rwa [length_unitSternBrocotLevel] at hm
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · left; have hk : k ≤ 2 ^ n := by rw [pow_succ'] at hm'; omega
      refine ⟨(unitSternBrocotLevel n)[k]'(by rw [length_unitSternBrocotLevel]; omega),
        List.getElem_mem _, ?_⟩
      rw [← hp_eq, unitSternBrocotLevel_getElem_two_mul n k hk hm]
    · right; have hk : k < 2 ^ n := by rw [pow_succ'] at hm'; omega
      refine ⟨⟨k, hk⟩, ?_⟩; rw [← hp_eq]
  · rintro (⟨p, hp, rfl⟩ | ⟨k, rfl⟩)
    · rcases List.mem_iff_getElem.mp hp with ⟨k, hk, hp_eq⟩
      have hk' : k ≤ 2 ^ n := by rw [length_unitSternBrocotLevel] at hk; omega
      refine ⟨(unitSternBrocotLevel (n + 1))[2 * k]'(by
          rw [length_unitSternBrocotLevel, pow_succ']; omega),
        List.getElem_mem _, ?_⟩
      rw [← hp_eq, unitSternBrocotLevel_getElem_two_mul n k hk']
    · exact ⟨_, List.getElem_mem _, rfl⟩

/-- Disjointness of `Rat.unitSternBrocotSet n` and `Rat.unitSternBrocotNewSet n`. -/
theorem disjoint_unitSternBrocotSet_newSet (n : ℕ) :
    Disjoint (unitSternBrocotSet n) (unitSternBrocotNewSet n) := by
  rw [Finset.disjoint_left]; intro r hr₁ hr₂
  rw [unitSternBrocotSet_def, List.mem_toFinset, List.mem_map] at hr₁
  rcases hr₁ with ⟨p, hp, rfl⟩
  rcases List.mem_iff_getElem.mp hp with ⟨k, hk, hp_eq⟩
  have hk' : k ≤ 2 ^ n := by rw [length_unitSternBrocotLevel] at hk; omega
  rw [unitSternBrocotNewSet_def, Finset.mem_image] at hr₂; rcases hr₂ with ⟨j, -, hj⟩
  have hL : Int.pairToRat p = Int.pairToRat ((unitSternBrocotLevel (n + 1))[2 * k]'(by
      rw [length_unitSternBrocotLevel, pow_succ']; omega)) := by
    rw [← hp_eq, unitSternBrocotLevel_getElem_two_mul n k hk']
  rw [hL] at hj
  have hfin := (strictMono_unitSternBrocotLevel (n + 1)).injective
    (a₁ := ⟨2 * j.val + 1, by rw [pow_succ']; omega⟩)
    (a₂ := ⟨2 * k, by rw [pow_succ']; omega⟩) hj
  simp only [Fin.ext_iff] at hfin; omega

/-- The newly inserted mediant set equals `unitSternBrocotSet (n + 1) \ unitSternBrocotSet n`. -/
theorem unitSternBrocotNewSet_eq_sdiff (n : ℕ) :
    unitSternBrocotNewSet n = unitSternBrocotSet (n + 1) \ unitSternBrocotSet n := by
  rw [unitSternBrocotSet_succ]
  exact (Finset.union_sdiff_cancel_left (disjoint_unitSternBrocotSet_newSet n)).symm

/-- Exact cardinality `(Rat.unitSternBrocotNewSet n).card = 2 ^ n`. -/
theorem card_unitSternBrocotNewSet (n : ℕ) : (unitSternBrocotNewSet n).card = 2 ^ n := by
  rw [unitSternBrocotNewSet_def, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    have hfin := (strictMono_unitSternBrocotLevel (n + 1)).injective
      (a₁ := ⟨2 * i.val + 1, by rw [pow_succ']; omega⟩)
      (a₂ := ⟨2 * j.val + 1, by rw [pow_succ']; omega⟩) hij
    simp only [Fin.ext_iff] at hfin; exact Fin.ext (by omega)

/-- Exact cardinality `(Rat.unitSternBrocotSet n).card = 2 ^ n + 1`. -/
theorem card_unitSternBrocotSet (n : ℕ) : (unitSternBrocotSet n).card = 2 ^ n + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [unitSternBrocotSet_succ,
      Finset.card_union_of_disjoint (disjoint_unitSternBrocotSet_newSet n),
      ih, card_unitSternBrocotNewSet, pow_succ']; omega

/-- Membership characterization for `Rat.unitSternBrocotSet n` in terms of `{0, 1}` and
unit-interval Stern–Brocot words of length `< n`. -/
theorem mem_unitSternBrocotSet_iff {n : ℕ} {r : ℚ} :
    r ∈ unitSternBrocotSet n ↔
      r = 0 ∨ r = 1 ∨ ∃ w : List Bool, w.length < n ∧ (unitSternBrocotVal w : ℚ) = r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [unitSternBrocotSet_succ, Finset.mem_union, ih, mem_unitSternBrocotNewSet_iff]
    constructor
    · rintro ((rfl | rfl | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩)
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr ⟨w, Nat.lt_succ_of_lt hw, rfl⟩)
      · exact .inr (.inr ⟨w, by omega, rfl⟩)
    · rintro (rfl | rfl | ⟨w, hw, rfl⟩)
      · exact .inl (.inl rfl)
      · exact .inl (.inr (.inl rfl))
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hw with hlt | heq
        · exact .inl (.inr (.inr ⟨w, hlt, rfl⟩))
        · exact .inr ⟨w, heq, rfl⟩

/-- Inclusion of `Rat.fareyFinset n` into `Rat.unitSternBrocotSet (n - 1)` for every `n ≥ 1`. -/
theorem fareyFinset_subset_unitSternBrocotSet {n : ℕ} (hn : 1 ≤ n) :
    fareyFinset n ⊆ unitSternBrocotSet (n - 1) := by
  intro r hr; rw [mem_fareyFinset] at hr; rw [mem_unitSternBrocotSet_iff]
  rcases eq_or_lt_of_le hr.1.1 with rfl | hr0
  · exact .inl rfl
  · rcases eq_or_lt_of_le hr.1.2 with rfl | hr1
    · exact .inr (.inl rfl)
    · right; right
      let r' : {x : ℚ // 0 < x ∧ x < 1} := ⟨r, hr0, hr1⟩
      refine ⟨unitSternBrocotEquiv.symm r', ?_,
        congrArg Subtype.val (unitSternBrocotEquiv_symm_apply_eq r')⟩
      have hlen := length_unitSternBrocotEquiv_symm_add_two_le r'
      have hden : r'.val.den ≤ n := hr.2; omega

/-- Exhaustiveness of the level sets: `⋃ n, (unitSternBrocotSet n : Set ℚ) = Set.Icc (0 : ℚ) 1`. -/
theorem iUnion_unitSternBrocotSet :
    (⋃ n : ℕ, (unitSternBrocotSet n : Set ℚ)) = Set.Icc (0 : ℚ) 1 := by
  ext r; simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_Icc]
  constructor
  · rintro ⟨n, hn⟩; rw [unitSternBrocotSet_def, List.mem_toFinset, List.mem_map] at hn
    rcases hn with ⟨p, hp, rfl⟩; have hred := isUnitReducedPair_unitSternBrocotLevel hp
    exact ⟨hred.pairToRat_nonneg, hred.pairToRat_le_one⟩
  · rintro ⟨hr0, hr1⟩; refine ⟨r.den - 1, fareyFinset_subset_unitSternBrocotSet r.den_pos ?_⟩
    rw [mem_fareyFinset]; exact ⟨⟨hr0, hr1⟩, le_rfl⟩

/-! ### Unit-Interval Stern–Brocot Graph, Tree Structure, Children, and Ancestor Brackets -/

/-- The unit-interval Stern–Brocot graph on `{r : ℚ // 0 < r ∧ r < 1}`, induced by pulling back
`SimpleGraph.binaryTreeGraph` along `unitSternBrocotEquiv.symm`. -/
@[expose] noncomputable def unitSternBrocotGraph : SimpleGraph {r : ℚ // 0 < r ∧ r < 1} :=
  SimpleGraph.comap unitSternBrocotEquiv.symm SimpleGraph.binaryTreeGraph

lemma unitSternBrocotGraph_def :
    unitSternBrocotGraph =
      SimpleGraph.comap unitSternBrocotEquiv.symm SimpleGraph.binaryTreeGraph := rfl

/-- Adjacency characterization for `PaperLib.Rat.unitSternBrocotGraph`. -/
@[grind =] theorem unitSternBrocotGraph_adj_iff (r s : {r : ℚ // 0 < r ∧ r < 1}) :
    unitSternBrocotGraph.Adj r s ↔
      (∃ b : Bool, unitSternBrocotEquiv.symm r = b :: unitSternBrocotEquiv.symm s) ∨
        (∃ b : Bool, unitSternBrocotEquiv.symm s = b :: unitSternBrocotEquiv.symm r) := by
  rw [unitSternBrocotGraph_def, SimpleGraph.comap_adj, SimpleGraph.binaryTreeGraph_adj]

/-- Canonical graph isomorphism
`PaperLib.Rat.unitSternBrocotGraph ≃g SimpleGraph.binaryTreeGraph`. -/
@[expose] noncomputable def unitSternBrocotGraphIso :
    unitSternBrocotGraph ≃g SimpleGraph.binaryTreeGraph :=
  SimpleGraph.Iso.comap unitSternBrocotEquiv.symm SimpleGraph.binaryTreeGraph

@[simp, grind =] lemma unitSternBrocotGraphIso_apply (r : {r : ℚ // 0 < r ∧ r < 1}) :
    unitSternBrocotGraphIso r = unitSternBrocotEquiv.symm r := rfl

@[simp, grind =] lemma unitSternBrocotGraphIso_symm_apply (w : List Bool) :
    unitSternBrocotGraphIso.symm w = unitSternBrocotEquiv w := rfl

/-- The unit-interval Stern–Brocot graph is a tree. -/
theorem isTree_unitSternBrocotGraph : unitSternBrocotGraph.IsTree :=
  unitSternBrocotGraphIso.isTree_iff.mpr SimpleGraph.binaryTreeGraph_isTree

/-- Every rational in `(0, 1)` has finite degree (at most three neighbors) in
`PaperLib.Rat.unitSternBrocotGraph`. -/
theorem unitSternBrocotGraph_neighborSet_finite (r : {r : ℚ // 0 < r ∧ r < 1}) :
    (unitSternBrocotGraph.neighborSet r).Finite := by
  rw [unitSternBrocotGraph_def, SimpleGraph.neighborSet_comap]
  exact (SimpleGraph.binaryTreeGraph_neighborSet_finite (unitSternBrocotEquiv.symm r)).preimage
    unitSternBrocotEquiv.symm.injective.injOn

private noncomputable def cayleyUnitGraphIso : sternBrocotGraph ≃g unitSternBrocotGraph where
  toEquiv := cayleyUnitEquiv.toEquiv
  map_rel_iff' {p q} := by
    change unitSternBrocotGraph.Adj (cayleyUnitEquiv p) (cayleyUnitEquiv q) ↔
      sternBrocotGraph.Adj p q
    rw [unitSternBrocotGraph_adj_iff, sternBrocotGraph_adj_iff]
    simp [unitSternBrocotEquiv_symm_eq]

private lemma cayleyUnitGraphIso_apply (q : {q : ℚ // 0 < q}) :
    cayleyUnitGraphIso q = cayleyUnitEquiv q := rfl

private lemma cayleyUnitEquiv_one : cayleyUnitEquiv ⟨1, one_pos⟩ = ⟨1 / 2, by norm_num⟩ := by
  ext; simp; norm_num

/-- The left child of `r : {r : ℚ // 0 < r ∧ r < 1}` in the unit-interval Stern–Brocot tree. -/
@[expose] noncomputable def unitSternBrocotLeftChild (r : {r : ℚ // 0 < r ∧ r < 1}) :
    {r : ℚ // 0 < r ∧ r < 1} := unitSternBrocotVal (false :: unitSternBrocotEquiv.symm r)

/-- The right child of `r : {r : ℚ // 0 < r ∧ r < 1}` in the unit-interval Stern–Brocot tree. -/
@[expose] noncomputable def unitSternBrocotRightChild (r : {r : ℚ // 0 < r ∧ r < 1}) :
    {r : ℚ // 0 < r ∧ r < 1} := unitSternBrocotVal (true :: unitSternBrocotEquiv.symm r)

lemma unitSternBrocotLeftChild_def (r : {r : ℚ // 0 < r ∧ r < 1}) :
    unitSternBrocotLeftChild r = unitSternBrocotVal (false :: unitSternBrocotEquiv.symm r) := rfl

lemma unitSternBrocotRightChild_def (r : {r : ℚ // 0 < r ∧ r < 1}) :
    unitSternBrocotRightChild r = unitSternBrocotVal (true :: unitSternBrocotEquiv.symm r) := rfl

@[simp, grind =] lemma unitSternBrocotEquiv_symm_unitSternBrocotLeftChild
    (r : {r : ℚ // 0 < r ∧ r < 1}) :
    unitSternBrocotEquiv.symm (unitSternBrocotLeftChild r) = false :: unitSternBrocotEquiv.symm r :=
  by rw [unitSternBrocotLeftChild_def, unitSternBrocotEquiv_symm_unitSternBrocotVal]

@[simp, grind =] lemma unitSternBrocotEquiv_symm_unitSternBrocotRightChild
    (r : {r : ℚ // 0 < r ∧ r < 1}) :
    unitSternBrocotEquiv.symm (unitSternBrocotRightChild r) = true :: unitSternBrocotEquiv.symm r :=
  by rw [unitSternBrocotRightChild_def, unitSternBrocotEquiv_symm_unitSternBrocotVal]

/-- Strict ordering `unitSternBrocotLeftChild r < r` for every `r : {r : ℚ // 0 < r ∧ r < 1}`. -/
theorem unitSternBrocotLeftChild_lt (r : {r : ℚ // 0 < r ∧ r < 1}) :
    unitSternBrocotLeftChild r < r := by
  conv_rhs => rw [← unitSternBrocotEquiv_symm_apply_eq r]
  exact unitSternBrocotVal_append_false_lt [] (unitSternBrocotEquiv.symm r)

/-- Strict ordering `r < unitSternBrocotRightChild r` for every `r : {r : ℚ // 0 < r ∧ r < 1}`. -/
theorem lt_unitSternBrocotRightChild (r : {r : ℚ // 0 < r ∧ r < 1}) :
    r < unitSternBrocotRightChild r := by
  conv_lhs => rw [← unitSternBrocotEquiv_symm_apply_eq r]
  exact lt_unitSternBrocotVal_append_true [] (unitSternBrocotEquiv.symm r)

/-- Adjacency in `PaperLib.Rat.unitSternBrocotGraph` holds iff one vertex is a child of the
other. -/
theorem unitSternBrocotGraph_adj_iff_child (r s : {r : ℚ // 0 < r ∧ r < 1}) :
    unitSternBrocotGraph.Adj r s ↔
      s = unitSternBrocotLeftChild r ∨ s = unitSternBrocotRightChild r ∨
        r = unitSternBrocotLeftChild s ∨ r = unitSternBrocotRightChild s := by
  rw [unitSternBrocotGraph_adj_iff]; refine ⟨?_, ?_⟩
  · rintro (⟨b, hb⟩ | ⟨b, hb⟩) <;> cases b
    · exact .inr (.inr (.inl (unitSternBrocotEquiv.symm.injective (by simp [hb]))))
    · exact .inr (.inr (.inr (unitSternBrocotEquiv.symm.injective (by simp [hb]))))
    · exact .inl (unitSternBrocotEquiv.symm.injective (by simp [hb]))
    · exact .inr (.inl (unitSternBrocotEquiv.symm.injective (by simp [hb])))
  · rintro (rfl | rfl | rfl | rfl) <;>
      [exact .inr ⟨false, by simp⟩; exact .inr ⟨true, by simp⟩;
        exact .inl ⟨false, by simp⟩; exact .inl ⟨true, by simp⟩]

/-- Ancestor characterization in `PaperLib.Rat.unitSternBrocotGraph` rooted at `⟨1 / 2, _⟩`. -/
theorem isAncestor_unitSternBrocotGraph_iff_suffix (r s : {r : ℚ // 0 < r ∧ r < 1}) :
    isTree_unitSternBrocotGraph.IsAncestor ⟨1 / 2, by norm_num⟩ r s ↔
      unitSternBrocotEquiv.symm r <:+ unitSternBrocotEquiv.symm s := by
  have hd (x y : {r : ℚ // 0 < r ∧ r < 1}) : unitSternBrocotGraph.dist x y =
      sternBrocotGraph.dist (cayleyUnitEquiv.symm x) (cayleyUnitEquiv.symm y) := by
    simpa [cayleyUnitGraphIso_apply] using
      cayleyUnitGraphIso.dist_eq (cayleyUnitEquiv.symm x) (cayleyUnitEquiv.symm y)
  have hroot : cayleyUnitEquiv.symm ⟨1 / 2, by norm_num⟩ = ⟨1, one_pos⟩ := by
    rw [← cayleyUnitEquiv_one, OrderIso.symm_apply_apply]
  rw [SimpleGraph.IsTree.isAncestor_iff_dist_add_dist_eq, hd, hd, hd, hroot,
    ← SimpleGraph.IsTree.isAncestor_iff_dist_add_dist_eq (hG := isTree_sternBrocotGraph),
    isAncestor_sternBrocotGraph_iff_suffix]; rfl

/-- `unitSternBrocotLeftChild r` is a child of `r` in `(unitSternBrocotGraph, ⟨1 / 2, _⟩)`. -/
theorem isChild_unitSternBrocotLeftChild (r : {r : ℚ // 0 < r ∧ r < 1}) :
    isTree_unitSternBrocotGraph.IsChild ⟨1 / 2, by norm_num⟩ r (unitSternBrocotLeftChild r) := by
  rw [SimpleGraph.IsTree.isChild_def, unitSternBrocotGraph_adj_iff,
    isAncestor_unitSternBrocotGraph_iff_suffix, unitSternBrocotEquiv_symm_unitSternBrocotLeftChild]
  exact ⟨.inr ⟨false, rfl⟩, List.suffix_cons false (unitSternBrocotEquiv.symm r)⟩

/-- `unitSternBrocotRightChild r` is a child of `r` in `(unitSternBrocotGraph, ⟨1 / 2, _⟩)`. -/
theorem isChild_unitSternBrocotRightChild (r : {r : ℚ // 0 < r ∧ r < 1}) :
    isTree_unitSternBrocotGraph.IsChild ⟨1 / 2, by norm_num⟩ r (unitSternBrocotRightChild r) := by
  rw [SimpleGraph.IsTree.isChild_def, unitSternBrocotGraph_adj_iff,
    isAncestor_unitSternBrocotGraph_iff_suffix, unitSternBrocotEquiv_symm_unitSternBrocotRightChild]
  exact ⟨.inr ⟨true, rfl⟩, List.suffix_cons true (unitSternBrocotEquiv.symm r)⟩

/-- Characterization of children in `(unitSternBrocotGraph, ⟨1 / 2, _⟩)`. -/
theorem isChild_unitSternBrocotGraph_iff (r s : {r : ℚ // 0 < r ∧ r < 1}) :
    isTree_unitSternBrocotGraph.IsChild ⟨1 / 2, by norm_num⟩ r s ↔
      s = unitSternBrocotLeftChild r ∨ s = unitSternBrocotRightChild r := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun e ↦ e ▸ isChild_unitSternBrocotLeftChild r)
    (fun e ↦ e ▸ isChild_unitSternBrocotRightChild r)⟩
  rw [SimpleGraph.IsTree.isChild_def, unitSternBrocotGraph_adj_iff,
    isAncestor_unitSternBrocotGraph_iff_suffix] at h
  rcases h.1 with ⟨b, hb⟩ | ⟨b, hb⟩
  · have hlen := h.2.length_le; rw [hb, List.length_cons] at hlen; omega
  · cases b <;> [left; right] <;> exact unitSternBrocotEquiv.symm.injective (by simp [hb])

private lemma mediant_pairToRat_of_isUnitReduced {p₁ p₂ : ℤ × ℤ}
    (h1 : Int.IsUnitReducedPair p₁) (h2 : Int.IsUnitReducedPair p₂) :
    mediant (Int.pairToRat p₁) (Int.pairToRat p₂) = Int.pairToRat (Int.fareyMediant p₁ p₂) := by
  have hr1 := h1.reducedPair_pairToRat; have hr2 := h2.reducedPair_pairToRat
  have hd1 : ((Int.pairToRat p₁).den : ℚ) = p₁.2 := by
    exact_mod_cast (by simpa using congrArg Prod.snd hr1 : ((Int.pairToRat p₁).den : ℤ) = p₁.2)
  have hd2 : ((Int.pairToRat p₂).den : ℚ) = p₂.2 := by
    exact_mod_cast (by simpa using congrArg Prod.snd hr2 : ((Int.pairToRat p₂).den : ℤ) = p₂.2)
  rw [mediant_def, show (Int.pairToRat p₁).num = p₁.1 by simpa using congrArg Prod.fst hr1,
    show (Int.pairToRat p₂).num = p₂.1 by simpa using congrArg Prod.fst hr2,
    Nat.cast_add, hd1, hd2, Int.pairToRat_def, Int.fareyMediant_fst, Int.fareyMediant_snd]
  push_cast; rfl

/-- The left child `unitSternBrocotLeftChild r` equals the rational mediant of the left bracket
endpoint `Int.pairToRat (Int.unitSternBrocotInterval (unitSternBrocotEquiv.symm r)).1` and `r.1`. -/
theorem unitSternBrocotLeftChild_eq_mediant_leftBracket (r : {r : ℚ // 0 < r ∧ r < 1}) :
    (unitSternBrocotLeftChild r : ℚ) =
      mediant
        (Int.pairToRat (Int.unitSternBrocotInterval (unitSternBrocotEquiv.symm r)).1) r.val := by
  set w := unitSternBrocotEquiv.symm r
  have hbr := Int.isStandardFareyInterval_unitSternBrocotInterval w
  conv_rhs => rw [← unitSternBrocotEquiv_symm_apply_eq r, coe_unitSternBrocotVal]
  rw [mediant_pairToRat_of_isUnitReduced hbr.left_isUnitReducedPair
      (Int.isUnitReducedPair_unitSternBrocotPair w),
    unitSternBrocotLeftChild_def, coe_unitSternBrocotVal, Int.unitSternBrocotPair_def,
    Int.unitSternBrocotInterval_false_cons, Int.fareyLeftSubinterval_fst,
    Int.fareyLeftSubinterval_snd, ← Int.unitSternBrocotPair_def w]

/-- The right child `unitSternBrocotRightChild r` equals the rational mediant of `r.1` and
`Int.pairToRat (Int.unitSternBrocotInterval (unitSternBrocotEquiv.symm r)).2`. -/
theorem unitSternBrocotRightChild_eq_mediant_rightBracket (r : {r : ℚ // 0 < r ∧ r < 1}) :
    (unitSternBrocotRightChild r : ℚ) =
      mediant r.val
        (Int.pairToRat (Int.unitSternBrocotInterval (unitSternBrocotEquiv.symm r)).2) := by
  set w := unitSternBrocotEquiv.symm r
  have hbr := Int.isStandardFareyInterval_unitSternBrocotInterval w
  conv_rhs => rw [← unitSternBrocotEquiv_symm_apply_eq r, coe_unitSternBrocotVal]
  rw [mediant_pairToRat_of_isUnitReduced (Int.isUnitReducedPair_unitSternBrocotPair w)
      hbr.right_isUnitReducedPair,
    unitSternBrocotRightChild_def, coe_unitSternBrocotVal, Int.unitSternBrocotPair_def,
    Int.unitSternBrocotInterval_true_cons, Int.fareyRightSubinterval_fst,
    Int.fareyRightSubinterval_snd, ← Int.unitSternBrocotPair_def w]

private lemma cayleyUnitEquiv_pairToRat {u : ℤ × ℤ} (hu1 : 0 < u.1) (hu2 : 0 < u.2) :
    (cayleyUnitEquiv ⟨Int.pairToRat u,
      div_pos (Int.cast_pos.mpr hu1) (Int.cast_pos.mpr hu2)⟩ : ℚ) =
      Int.pairToRat (Int.sternUnitMap u) := by
  rw [cayleyUnitEquiv_apply]; dsimp only
  rw [Int.sternUnitMap_apply, Int.pairToRat_def, Int.pairToRat_def]
  have h2 : (u.2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu2.ne'
  have hden : (1 : ℚ) + (u.1 : ℚ) / (u.2 : ℚ) = ((u.1 : ℚ) + (u.2 : ℚ)) / (u.2 : ℚ) := by
    field_simp; ring
  rw [hden, div_div_div_cancel_right₀ h2]; push_cast; rfl

private lemma isAncestor_unit_iff_cayley {x y : {q : ℚ // 0 < q}} :
    isTree_unitSternBrocotGraph.IsAncestor ⟨1 / 2, by norm_num⟩
        (cayleyUnitEquiv x) (cayleyUnitEquiv y) ↔
      isTree_sternBrocotGraph.IsAncestor ⟨1, one_pos⟩ x y := by
  rw [isAncestor_unitSternBrocotGraph_iff_suffix, isAncestor_sternBrocotGraph_iff_suffix]
  simp [unitSternBrocotEquiv_symm_eq]

private lemma not_ancestor_between_cayley {x y z : {q : ℚ // 0 < q}}
    (h : ∀ a : {q : ℚ // 0 < q},
      isTree_sternBrocotGraph.IsAncestor ⟨1, one_pos⟩ a z → ¬ (x < a ∧ a < y)) :
    ∀ a : {r : ℚ // 0 < r ∧ r < 1},
      isTree_unitSternBrocotGraph.IsAncestor ⟨1 / 2, by norm_num⟩ a (cayleyUnitEquiv z) →
        ¬ (cayleyUnitEquiv x < a ∧ a < cayleyUnitEquiv y) := by
  intro a ha ⟨hxa, hay⟩
  rw [show a = cayleyUnitEquiv (cayleyUnitEquiv.symm a) from
    (cayleyUnitEquiv.apply_symm_apply a).symm] at ha hxa hay
  exact h (cayleyUnitEquiv.symm a) (isAncestor_unit_iff_cayley.mp ha)
    ⟨cayleyUnitEquiv.lt_iff_lt.mp hxa, cayleyUnitEquiv.lt_iff_lt.mp hay⟩

/-- When `(PaperLib.Int.unitSternBrocotInterval (unitSternBrocotEquiv.symm r)).1 ≠ (0, 1)`, it
defines an ancestor of `r` in `(0, 1) ∩ ℚ` strictly below `r` with no ancestor of `r` strictly
between. -/
theorem isAncestor_unitLeftBracket_closest (r : {r : ℚ // 0 < r ∧ r < 1})
    (hne : (Int.unitSternBrocotInterval (unitSternBrocotEquiv.symm r)).1 ≠ (0, 1)) :
    let l : {x : ℚ // 0 < x ∧ x < 1} :=
      ⟨Int.pairToRat (Int.unitSternBrocotInterval (unitSternBrocotEquiv.symm r)).1,
        Int.IsStandardFareyInterval.pairToRat_left_pos_lt_one_of_ne
          (Int.isStandardFareyInterval_unitSternBrocotInterval _) hne⟩
    isTree_unitSternBrocotGraph.IsAncestor ⟨1 / 2, by norm_num⟩ l r ∧ l < r ∧
      ∀ a : {x : ℚ // 0 < x ∧ x < 1},
        isTree_unitSternBrocotGraph.IsAncestor ⟨1 / 2, by norm_num⟩ a r → ¬ (l < a ∧ a < r) := by
  dsimp only; set q := cayleyUnitEquiv.symm r
  have hne_q : (Int.sternBrocotInterval (sternBrocotEquiv.symm q)).1 ≠ (0, 1) := by
    intro h0; apply hne
    change (Int.unitSternBrocotInterval (sternBrocotEquiv.symm q)).1 = (0, 1)
    rw [Int.unitSternBrocotInterval_eq_map_sternBrocotInterval, h0]; simp
  have hcl := isAncestor_leftBracket_closest q hne_q; dsimp only at hcl
  have hbr_q := Int.isPosRatBracket_sternBrocotInterval (sternBrocotEquiv.symm q)
  have hl_eq :
      (⟨Int.pairToRat (Int.unitSternBrocotInterval (unitSternBrocotEquiv.symm r)).1,
        Int.IsStandardFareyInterval.pairToRat_left_pos_lt_one_of_ne
          (Int.isStandardFareyInterval_unitSternBrocotInterval _) hne⟩ :
          {x : ℚ // 0 < x ∧ x < 1}) =
        cayleyUnitEquiv ⟨Int.pairToRat (Int.sternBrocotInterval (sternBrocotEquiv.symm q)).1,
          hbr_q.pairToRat_left_pos_of_ne hne_q⟩ := by
    ext; dsimp only; rw [Int.unitSternBrocotInterval_eq_map_sternBrocotInterval]
    exact (cayleyUnitEquiv_pairToRat (hbr_q.left_fst_pos_of_ne hne_q) hbr_q.left_snd_pos).symm
  rw [hl_eq, show r = cayleyUnitEquiv q from (cayleyUnitEquiv.apply_symm_apply r).symm]
  exact ⟨isAncestor_unit_iff_cayley.mpr hcl.1, cayleyUnitEquiv.lt_iff_lt.mpr hcl.2.1,
    not_ancestor_between_cayley hcl.2.2⟩

/-- When `(PaperLib.Int.unitSternBrocotInterval (unitSternBrocotEquiv.symm r)).2 ≠ (1, 1)`, it
defines an ancestor of `r` in `(0, 1) ∩ ℚ` strictly above `r` with no ancestor of `r` strictly
between. -/
theorem isAncestor_unitRightBracket_closest (r : {r : ℚ // 0 < r ∧ r < 1})
    (hne : (Int.unitSternBrocotInterval (unitSternBrocotEquiv.symm r)).2 ≠ (1, 1)) :
    let s : {x : ℚ // 0 < x ∧ x < 1} :=
      ⟨Int.pairToRat (Int.unitSternBrocotInterval (unitSternBrocotEquiv.symm r)).2,
        Int.IsStandardFareyInterval.pairToRat_right_pos_lt_one_of_ne
          (Int.isStandardFareyInterval_unitSternBrocotInterval _) hne⟩
    isTree_unitSternBrocotGraph.IsAncestor ⟨1 / 2, by norm_num⟩ s r ∧ r < s ∧
      ∀ a : {x : ℚ // 0 < x ∧ x < 1},
        isTree_unitSternBrocotGraph.IsAncestor ⟨1 / 2, by norm_num⟩ a r → ¬ (r < a ∧ a < s) := by
  dsimp only; set q := cayleyUnitEquiv.symm r
  have hne_q : (Int.sternBrocotInterval (sternBrocotEquiv.symm q)).2 ≠ (1, 0) := by
    intro h0; apply hne
    change (Int.unitSternBrocotInterval (sternBrocotEquiv.symm q)).2 = (1, 1)
    rw [Int.unitSternBrocotInterval_eq_map_sternBrocotInterval, h0]; simp
  have hcl := isAncestor_rightBracket_closest q hne_q; dsimp only at hcl
  have hbr_q := Int.isPosRatBracket_sternBrocotInterval (sternBrocotEquiv.symm q)
  have hs_eq :
      (⟨Int.pairToRat (Int.unitSternBrocotInterval (unitSternBrocotEquiv.symm r)).2,
        Int.IsStandardFareyInterval.pairToRat_right_pos_lt_one_of_ne
          (Int.isStandardFareyInterval_unitSternBrocotInterval _) hne⟩ :
          {x : ℚ // 0 < x ∧ x < 1}) =
        cayleyUnitEquiv ⟨Int.pairToRat (Int.sternBrocotInterval (sternBrocotEquiv.symm q)).2,
          hbr_q.pairToRat_right_pos_of_ne hne_q⟩ := by
    ext; dsimp only; rw [Int.unitSternBrocotInterval_eq_map_sternBrocotInterval]
    exact (cayleyUnitEquiv_pairToRat hbr_q.right_fst_pos (hbr_q.right_snd_pos_of_ne hne_q)).symm
  rw [hs_eq, show r = cayleyUnitEquiv q from (cayleyUnitEquiv.apply_symm_apply r).symm]
  exact ⟨isAncestor_unit_iff_cayley.mpr hcl.1, cayleyUnitEquiv.lt_iff_lt.mpr hcl.2.1,
    not_ancestor_between_cayley hcl.2.2⟩

/-- Concrete positive witness: `1 / 2` and `1 / 3` are adjacent in
`PaperLib.Rat.unitSternBrocotGraph`. -/
theorem unitSternBrocotGraph_adj_one_half_one_third :
    unitSternBrocotGraph.Adj ⟨1 / 2, by norm_num⟩ ⟨1 / 3, by norm_num⟩ := by
  rw [unitSternBrocotGraph_adj_iff,
    show unitSternBrocotEquiv.symm ⟨1 / 2, by norm_num⟩ = [] by
      rw [← unitSternBrocotVal_nil, unitSternBrocotEquiv_symm_unitSternBrocotVal],
    show unitSternBrocotEquiv.symm ⟨1 / 3, by norm_num⟩ = [false] by
      rw [← unitSternBrocotVal_singleton_false, unitSternBrocotEquiv_symm_unitSternBrocotVal]]
  exact Or.inr ⟨false, rfl⟩

/-- Concrete negative witness: `1 / 2` and `1 / 4` are not adjacent in
`PaperLib.Rat.unitSternBrocotGraph`. -/
theorem not_unitSternBrocotGraph_adj_one_half_one_fourth :
    ¬ unitSternBrocotGraph.Adj ⟨1 / 2, by norm_num⟩ ⟨1 / 4, by norm_num⟩ := by
  have h14 : unitSternBrocotVal [false, false] = ⟨1 / 4, by norm_num⟩ := by
    ext; simp [coe_unitSternBrocotVal, Int.pairToRat_def, Int.unitSternBrocotPair_def]
  rw [unitSternBrocotGraph_adj_iff,
    show unitSternBrocotEquiv.symm ⟨1 / 2, by norm_num⟩ = [] by
      rw [← unitSternBrocotVal_nil, unitSternBrocotEquiv_symm_unitSternBrocotVal],
    show unitSternBrocotEquiv.symm ⟨1 / 4, by norm_num⟩ = [false, false] by
      rw [← h14, unitSternBrocotEquiv_symm_unitSternBrocotVal]]
  rintro (⟨b, hb⟩ | ⟨b, hb⟩) <;> simp at hb

end PaperLib.Rat
