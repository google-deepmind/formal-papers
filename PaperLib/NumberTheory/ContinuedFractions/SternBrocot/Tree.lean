module

public import PaperLib.NumberTheory.ContinuedFractions.SternDiatomic.Basic
public import PaperLib.NumberTheory.Farey.DyadicSubdivision
public import PaperLib.NumberTheory.Farey.Mediant
public import PaperLib.Combinatorics.LocalGraphTopology.PlanarTree
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# The Stern–Brocot Tree on Positive Rationals

This module develops the Stern–Brocot tree as a bijection `PaperLib.Rat.sternBrocotEquiv` between
binary words `List Bool` and positive rationals `{q : ℚ // 0 < q}`, together with its graph
`PaperLib.Rat.sternBrocotGraph` isomorphic to `SimpleGraph.binaryTreeGraph`, its mediant child
maps, and its ancestor-bracket ordering theory.

## Main definitions

- **Positive-rational Farey brackets (`PaperLib.Int`)**: `PaperLib.Int.posRatFareyInterval`,
  `PaperLib.Int.IsPosRatBracket`, `PaperLib.Int.sternBrocotInterval`,
  `PaperLib.Int.sternBrocotPair`.
- **Binary indexing (`PaperLib.Nat`)**: `PaperLib.Nat.sternWordIdx`.
- **Stern–Brocot bijection and rooted tree (`PaperLib.Rat`)**: `PaperLib.Rat.sternBrocotVal`,
  `PaperLib.Rat.sternBrocotEquiv`, `PaperLib.Rat.sternBrocotGraph`,
  `PaperLib.Rat.sternBrocotGraphIso`, `PaperLib.Rat.sternBrocotLeftChild`,
  `PaperLib.Rat.sternBrocotRightChild`.

## Main results

- **Bracket invariants (`PaperLib.Int`)**: `PaperLib.Int.isPosRatBracket_sternBrocotInterval`,
  `PaperLib.Int.gcd_sternBrocotPair_eq_one`, `PaperLib.Int.areFareyNeighbors_sternBrocotInterval`,
  `PaperLib.Int.exists_bezout_sternBrocotPair`.
- **Generalized Stern row bridge (`PaperLib.Nat`)**: `PaperLib.Nat.sternWordIdx_lt_two_pow`,
  `PaperLib.Nat.sternBrocotInterval_eq_sternRowGen`,
  `PaperLib.Nat.sternBrocotPair_eq_sternRowGen`, `PaperLib.Nat.sternBrocotPair_eq_fusc`.
- **Bijection and depth bound (`PaperLib.Rat`)**: `PaperLib.Rat.reducedPair_sternBrocotVal`,
  `PaperLib.Rat.sternBrocotVal_injective`, `PaperLib.Rat.exists_sternBrocotVal_eq`,
  `PaperLib.Rat.length_sternBrocotEquiv_symm_add_two_le`.
- **Treehood, children, and ancestor brackets (`PaperLib.Rat`)**:
  `PaperLib.Rat.isTree_sternBrocotGraph`, `PaperLib.Rat.sternBrocotGraph_neighborSet_finite`,
  `PaperLib.Rat.sternBrocotLeftChild_lt`, `PaperLib.Rat.lt_sternBrocotRightChild`,
  `PaperLib.Rat.sternBrocotGraph_adj_iff_child`, `PaperLib.Rat.isChild_sternBrocotLeftChild`,
  `PaperLib.Rat.isChild_sternBrocotRightChild`, `PaperLib.Rat.isChild_sternBrocotGraph_iff`,
  `PaperLib.Rat.isAncestor_sternBrocotGraph_iff_suffix`,
  `PaperLib.Rat.sternBrocotLeftChild_eq_mediant_leftBracket`,
  `PaperLib.Rat.sternBrocotRightChild_eq_mediant_rightBracket`,
  `PaperLib.Rat.isAncestor_leftBracket_closest`,
  `PaperLib.Rat.isAncestor_rightBracket_closest`.

## References

- M. Lothaire, *Algebraic Combinatorics on Words*, Cambridge University Press, 2002,
  DOI `10.1017/cbo9781107326019`.
- J.-P. Allouche and J. Shallit, *Automatic Sequences*, Cambridge University Press, 2003,
  DOI `10.1017/cbo9780511546563`.
- M. Kesseböhmer and B. O. Stratmann, *A multifractal analysis for Stern-Brocot intervals,
  continued fractions and diophantine growth rates*, J. Reine Angew. Math. (2007),
  DOI `10.1515/crelle.2007.029`.
- B. Bates, M. Bunder, and K. Tognetti, *Linking the Calkin–Wilf and Stern–Brocot trees*,
  European J. Combin. (2010), DOI `10.1016/j.ejc.2010.04.002`.
- N. Calkin and H. S. Wilf, *Recounting the Rationals*, Amer. Math. Monthly (2000),
  DOI `10.1080/00029890.2000.12005205`.
* Charles Alba, Nathan Hill, *The Farey Sequence, Stern-Brocot Tree and Euclid's Theorem*,
  arXiv:2011.06318 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Int

open _root_.Int

/-! ### Positive-Rational Farey Brackets and Stern–Brocot Subdivision -/

/-- The initial positive-rational Farey bracket $((0, 1), (1, 0))$ corresponding to
$(0 / 1, 1 / 0)$ (representing $(0, \infty)$). -/
@[expose] def posRatFareyInterval : (ℤ × ℤ) × (ℤ × ℤ) := ((0, 1), (1, 0))

/-- Definitional unfolding of `PaperLib.Int.posRatFareyInterval`. -/
lemma posRatFareyInterval_def : posRatFareyInterval = ((0, 1), (1, 0)) := rfl

/-- Left endpoint of `PaperLib.Int.posRatFareyInterval` is `(0, 1)`. -/
@[simp, grind =] lemma posRatFareyInterval_fst : posRatFareyInterval.1 = (0, 1) := rfl

/-- Right endpoint of `PaperLib.Int.posRatFareyInterval` is `(1, 0)`. -/
@[simp, grind =] lemma posRatFareyInterval_snd : posRatFareyInterval.2 = (1, 0) := rfl

/-- A bracket $J = (u, v) \in (\mathbb{Z} \times \mathbb{Z})^2$ is a *positive-rational Farey
bracket* if $u_1 \ge 0$, $u_2 > 0$, $v_1 > 0$, $v_2 \ge 0$, and $u, v$ are Farey neighbors. -/
def IsPosRatBracket (J : (ℤ × ℤ) × (ℤ × ℤ)) : Prop :=
  0 ≤ J.1.1 ∧ 0 < J.1.2 ∧ 0 < J.2.1 ∧ 0 ≤ J.2.2 ∧ AreFareyNeighbors J.1 J.2

/-- Definitional characterization of `PaperLib.Int.IsPosRatBracket`. -/
lemma isPosRatBracket_def (J : (ℤ × ℤ) × (ℤ × ℤ)) :
    IsPosRatBracket J ↔ 0 ≤ J.1.1 ∧ 0 < J.1.2 ∧ 0 < J.2.1 ∧ 0 ≤ J.2.2 ∧
      AreFareyNeighbors J.1 J.2 := Iff.rfl

/-- Unfolding characterization of `PaperLib.Int.IsPosRatBracket`. -/
@[grind =] lemma isPosRatBracket_iff {J : (ℤ × ℤ) × (ℤ × ℤ)} :
    IsPosRatBracket J ↔ 0 ≤ J.1.1 ∧ 0 < J.1.2 ∧ 0 < J.2.1 ∧ 0 ≤ J.2.2 ∧
      AreFareyNeighbors J.1 J.2 := Iff.rfl

/-- Decidability instance for `PaperLib.Int.IsPosRatBracket`. -/
instance instDecidableIsPosRatBracket (J : (ℤ × ℤ) × (ℤ × ℤ)) :
    Decidable (IsPosRatBracket J) := inferInstanceAs (Decidable
  (0 ≤ J.1.1 ∧ 0 < J.1.2 ∧ 0 < J.2.1 ∧ 0 ≤ J.2.2 ∧ AreFareyNeighbors J.1 J.2))

namespace IsPosRatBracket

/-- Nonnegativity of the left numerator of a positive-rational Farey bracket. -/
lemma left_fst_nonneg {J : (ℤ × ℤ) × (ℤ × ℤ)} (h : IsPosRatBracket J) : 0 ≤ J.1.1 := h.1

/-- Strict positivity of the left denominator of a positive-rational Farey bracket. -/
lemma left_snd_pos {J : (ℤ × ℤ) × (ℤ × ℤ)} (h : IsPosRatBracket J) : 0 < J.1.2 := h.2.1

/-- Strict positivity of the right numerator of a positive-rational Farey bracket. -/
lemma right_fst_pos {J : (ℤ × ℤ) × (ℤ × ℤ)} (h : IsPosRatBracket J) : 0 < J.2.1 := h.2.2.1

/-- Nonnegativity of the right denominator of a positive-rational Farey bracket. -/
lemma right_snd_nonneg {J : (ℤ × ℤ) × (ℤ × ℤ)} (h : IsPosRatBracket J) : 0 ≤ J.2.2 := h.2.2.2.1

/-- Endpoint pairs of a positive-rational Farey bracket are Farey neighbors. -/
lemma areFareyNeighbors {J : (ℤ × ℤ) × (ℤ × ℤ)} (h : IsPosRatBracket J) :
    AreFareyNeighbors J.1 J.2 := h.2.2.2.2

/-- Strict positivity of the mediant numerator of a positive-rational Farey bracket. -/
lemma mediant_fst_pos {J : (ℤ × ℤ) × (ℤ × ℤ)} (h : IsPosRatBracket J) :
    0 < (fareyMediant J.1 J.2).1 :=
  fareyMediant_fst J.1 J.2 ▸ add_pos_of_nonneg_of_pos h.left_fst_nonneg h.right_fst_pos

/-- Strict positivity of the mediant denominator of a positive-rational Farey bracket. -/
lemma mediant_snd_pos {J : (ℤ × ℤ) × (ℤ × ℤ)} (h : IsPosRatBracket J) :
    0 < (fareyMediant J.1 J.2).2 :=
  fareyMediant_snd J.1 J.2 ▸ add_pos_of_pos_of_nonneg h.left_snd_pos h.right_snd_nonneg

/-- Coprimality $\gcd(p_1 + p_2, q_1 + q_2) = 1$ for the mediant of a positive-rational Farey
bracket. -/
lemma gcd_mediant_eq_one {J : (ℤ × ℤ) × (ℤ × ℤ)} (h : IsPosRatBracket J) :
    (fareyMediant J.1 J.2).1.gcd (fareyMediant J.1 J.2).2 = 1 :=
  h.areFareyNeighbors.gcd_fareyMediant_eq_one

/-- The left subinterval of a positive-rational Farey bracket is a positive-rational Farey
bracket. -/
theorem leftSubinterval {J : (ℤ × ℤ) × (ℤ × ℤ)} (h : IsPosRatBracket J) :
    IsPosRatBracket (fareyLeftSubinterval J) := by
  rw [isPosRatBracket_iff, fareyLeftSubinterval_fst, fareyLeftSubinterval_snd]
  exact ⟨h.left_fst_nonneg, h.left_snd_pos, h.mediant_fst_pos, h.mediant_snd_pos.le,
    h.areFareyNeighbors.left_fareyMediant⟩

/-- The right subinterval of a positive-rational Farey bracket is a positive-rational Farey
bracket. -/
theorem rightSubinterval {J : (ℤ × ℤ) × (ℤ × ℤ)} (h : IsPosRatBracket J) :
    IsPosRatBracket (fareyRightSubinterval J) := by
  rw [isPosRatBracket_iff, fareyRightSubinterval_fst, fareyRightSubinterval_snd]
  exact ⟨h.mediant_fst_pos.le, h.mediant_snd_pos, h.right_fst_pos, h.right_snd_nonneg,
    h.areFareyNeighbors.fareyMediant_right⟩

/-- When `J.1 ≠ (0, 1)`, the left numerator of a positive-rational Farey bracket is strictly
positive. -/
lemma left_fst_pos_of_ne {J : (ℤ × ℤ) × (ℤ × ℤ)} (h : IsPosRatBracket J) (hne : J.1 ≠ (0, 1)) :
    0 < J.1.1 := by
  rcases eq_or_lt_of_le h.left_fst_nonneg with hzero | hpos
  · have habs : J.1.2.natAbs = 1 := by simpa [← hzero] using h.areFareyNeighbors.gcd_left_eq_one
    have hnonneg := h.left_snd_pos.le; exact absurd (Prod.ext hzero.symm (by omega)) hne
  · exact hpos

/-- When `J.2 ≠ (1, 0)`, the right denominator of a positive-rational Farey bracket is strictly
positive. -/
lemma right_snd_pos_of_ne {J : (ℤ × ℤ) × (ℤ × ℤ)} (h : IsPosRatBracket J) (hne : J.2 ≠ (1, 0)) :
    0 < J.2.2 := by
  rcases eq_or_lt_of_le h.right_snd_nonneg with hzero | hpos
  · have habs : J.2.1.natAbs = 1 := by simpa [← hzero] using h.areFareyNeighbors.gcd_right_eq_one
    have hnonneg := h.right_fst_pos.le; exact absurd (Prod.ext (by omega) hzero.symm) hne
  · exact hpos

/-- Strict positivity of `pairToRat J.1` when `J.1 ≠ (0, 1)`. -/
lemma pairToRat_left_pos_of_ne {J : (ℤ × ℤ) × (ℤ × ℤ)} (h : IsPosRatBracket J)
    (hne : J.1 ≠ (0, 1)) : 0 < pairToRat J.1 :=
  div_pos (Int.cast_pos.mpr (h.left_fst_pos_of_ne hne)) (Int.cast_pos.mpr h.left_snd_pos)

/-- Strict positivity of `pairToRat J.2` when `J.2 ≠ (1, 0)`. -/
lemma pairToRat_right_pos_of_ne {J : (ℤ × ℤ) × (ℤ × ℤ)} (h : IsPosRatBracket J)
    (hne : J.2 ≠ (1, 0)) : 0 < pairToRat J.2 :=
  div_pos (Int.cast_pos.mpr h.right_fst_pos) (Int.cast_pos.mpr (h.right_snd_pos_of_ne hne))

end IsPosRatBracket

/-- The initial bracket `PaperLib.Int.posRatFareyInterval` is a positive-rational Farey bracket. -/
theorem isPosRatBracket_posRatFareyInterval : IsPosRatBracket posRatFareyInterval := by
  rw [isPosRatBracket_iff, posRatFareyInterval_fst, posRatFareyInterval_snd, areFareyNeighbors_iff]
  norm_num

/-- Satisfiability witness for `PaperLib.Int.IsPosRatBracket`. -/
theorem exists_isPosRatBracket : ∃ J : (ℤ × ℤ) × (ℤ × ℤ), IsPosRatBracket J :=
  ⟨posRatFareyInterval, isPosRatBracket_posRatFareyInterval⟩

/-- Non-tautology witness for `PaperLib.Int.IsPosRatBracket`. -/
theorem exists_not_isPosRatBracket : ∃ J : (ℤ × ℤ) × (ℤ × ℤ), ¬ IsPosRatBracket J :=
  ⟨((1, 1), (0, 1)), by decide⟩

/-- The Stern–Brocot Farey bracket attached to a binary path `w : List Bool` (where the head of
`w` specifies the deepest branch and `[]` denotes the root bracket `((0, 1), (1, 0))`). -/
@[expose] def sternBrocotInterval : List Bool → (ℤ × ℤ) × (ℤ × ℤ)
  | [] => posRatFareyInterval
  | b :: w => if b then fareyRightSubinterval (sternBrocotInterval w)
    else fareyLeftSubinterval (sternBrocotInterval w)

/-- Base evaluation of `PaperLib.Int.sternBrocotInterval` at `[]`. -/
@[simp, grind =] lemma sternBrocotInterval_nil : sternBrocotInterval [] = posRatFareyInterval := rfl

/-- Left-branch evaluation of `PaperLib.Int.sternBrocotInterval` on `false :: w`. -/
@[simp, grind =] lemma sternBrocotInterval_false_cons (w : List Bool) :
    sternBrocotInterval (false :: w) = fareyLeftSubinterval (sternBrocotInterval w) := rfl

/-- Right-branch evaluation of `PaperLib.Int.sternBrocotInterval` on `true :: w`. -/
@[simp, grind =] lemma sternBrocotInterval_true_cons (w : List Bool) :
    sternBrocotInterval (true :: w) = fareyRightSubinterval (sternBrocotInterval w) := rfl

/-- Recursive evaluation of `PaperLib.Int.sternBrocotInterval` on `b :: w`. -/
lemma sternBrocotInterval_cons (b : Bool) (w : List Bool) :
    sternBrocotInterval (b :: w) = if b then fareyRightSubinterval (sternBrocotInterval w)
      else fareyLeftSubinterval (sternBrocotInterval w) := rfl

/-- Every Stern–Brocot interval `PaperLib.Int.sternBrocotInterval w` is a positive-rational Farey
bracket. -/
theorem isPosRatBracket_sternBrocotInterval (w : List Bool) :
    IsPosRatBracket (sternBrocotInterval w) := by
  induction w with
  | nil => exact isPosRatBracket_posRatFareyInterval
  | cons b w ih => cases b <;> [exact ih.leftSubinterval; exact ih.rightSubinterval]

/-- The reduced numerator-denominator pair of the Stern–Brocot vertex at binary word `w`, given by
the Farey mediant of the endpoints of `PaperLib.Int.sternBrocotInterval w`. -/
@[expose] def sternBrocotPair (w : List Bool) : ℤ × ℤ :=
  fareyMediant (sternBrocotInterval w).1 (sternBrocotInterval w).2

/-- Definitional unfolding of `PaperLib.Int.sternBrocotPair`. -/
lemma sternBrocotPair_def (w : List Bool) :
    sternBrocotPair w = fareyMediant (sternBrocotInterval w).1 (sternBrocotInterval w).2 := rfl

/-- Strict positivity of the numerator `(PaperLib.Int.sternBrocotPair w).1`. -/
lemma sternBrocotPair_fst_pos (w : List Bool) : 0 < (sternBrocotPair w).1 :=
  (isPosRatBracket_sternBrocotInterval w).mediant_fst_pos

/-- Strict positivity of the denominator `(PaperLib.Int.sternBrocotPair w).2`. -/
lemma sternBrocotPair_snd_pos (w : List Bool) : 0 < (sternBrocotPair w).2 :=
  (isPosRatBracket_sternBrocotInterval w).mediant_snd_pos

/-- Coprimality $\gcd(m_1, m_2) = 1$ for every Stern–Brocot pair
`PaperLib.Int.sternBrocotPair w`. -/
theorem gcd_sternBrocotPair_eq_one (w : List Bool) :
    (sternBrocotPair w).1.gcd (sternBrocotPair w).2 = 1 :=
  (isPosRatBracket_sternBrocotInterval w).gcd_mediant_eq_one

/-- Root evaluation `PaperLib.Int.sternBrocotPair [] = (1, 1)`. -/
@[simp, grind =] lemma sternBrocotPair_nil : sternBrocotPair [] = (1, 1) := by
  simp [sternBrocotPair_def, fareyMediant_mk]

/-- Left-child evaluation `PaperLib.Int.sternBrocotPair [false] = (1, 2)`. -/
@[simp, grind =] lemma sternBrocotPair_singleton_false : sternBrocotPair [false] = (1, 2) := by
  simp [sternBrocotPair_def, fareyMediant_mk]

/-- Right-child evaluation `PaperLib.Int.sternBrocotPair [true] = (2, 1)`. -/
@[simp, grind =] lemma sternBrocotPair_singleton_true : sternBrocotPair [true] = (2, 1) := by
  simp [sternBrocotPair_def, fareyMediant_mk]

/-- Unimodularity of every Stern–Brocot bracket `PaperLib.Int.sternBrocotInterval w`. -/
theorem areFareyNeighbors_sternBrocotInterval (w : List Bool) :
    AreFareyNeighbors (sternBrocotInterval w).1 (sternBrocotInterval w).2 :=
  (isPosRatBracket_sternBrocotInterval w).areFareyNeighbors

/-- Explicit Bézout witness `m₁ * x + m₂ * y = 1` for `m = PaperLib.Int.sternBrocotPair w`,
constructed directly from the endpoint determinant of `PaperLib.Int.sternBrocotInterval w`. -/
theorem exists_bezout_sternBrocotPair (w : List Bool) :
    ∃ x y : ℤ, (sternBrocotPair w).1 * x + (sternBrocotPair w).2 * y = 1 := by
  refine ⟨(sternBrocotInterval w).1.2, -(sternBrocotInterval w).1.1, ?_⟩
  have hdet := areFareyNeighbors_iff.mp (areFareyNeighbors_sternBrocotInterval w)
  rw [sternBrocotPair_def, fareyMediant_fst, fareyMediant_snd]; linear_combination hdet

end PaperLib.Int

namespace PaperLib.Nat

/-! ### Binary Word Indexing and Generalized Stern Row Bridge -/

/-- Big-endian dyadic index of a binary path `w : List Bool` in `ℕ`, where the head bit is the
least significant bit (`[] ↦ 0`, `b :: w ↦ 2 * sternWordIdx w + cond b 1 0`). -/
@[expose] def sternWordIdx : List Bool → ℕ
  | [] => 0
  | b :: w => 2 * sternWordIdx w + cond b 1 0

/-- Base evaluation of `PaperLib.Nat.sternWordIdx` at `[]`. -/
@[simp, grind =] lemma sternWordIdx_nil : sternWordIdx [] = 0 := rfl

/-- Left-branch evaluation of `PaperLib.Nat.sternWordIdx` on `false :: w`. -/
@[simp, grind =] lemma sternWordIdx_false_cons (w : List Bool) :
    sternWordIdx (false :: w) = 2 * sternWordIdx w := rfl

/-- Right-branch evaluation of `PaperLib.Nat.sternWordIdx` on `true :: w`. -/
@[simp, grind =] lemma sternWordIdx_true_cons (w : List Bool) :
    sternWordIdx (true :: w) = 2 * sternWordIdx w + 1 := rfl

/-- Recursive evaluation of `PaperLib.Nat.sternWordIdx` on `b :: w`. -/
lemma sternWordIdx_cons (b : Bool) (w : List Bool) :
    sternWordIdx (b :: w) = 2 * sternWordIdx w + cond b 1 0 := rfl

/-- Strict dyadic bound `sternWordIdx w < 2 ^ w.length` for every binary path `w`. -/
theorem sternWordIdx_lt_two_pow (w : List Bool) : sternWordIdx w < 2 ^ w.length := by
  induction w with
  | nil => simp
  | cons b w ih => cases b <;> simp [List.length_cons, pow_succ'] <;> omega

/-- Identification of `PaperLib.Int.sternBrocotInterval w` with the consecutive pair of entries of
the generalized Stern row `PaperLib.sternRowGen ((0, 1) : ℤ × ℤ) (1, 0) w.length` at index
`sternWordIdx w`. -/
theorem sternBrocotInterval_eq_sternRowGen (w : List Bool)
    (hidx₁ : sternWordIdx w <
      (PaperLib.sternRowGen ((0, 1) : ℤ × ℤ) (1, 0) w.length).length := by
      rw [PaperLib.length_sternRowGen]; exact Nat.lt_succ_of_lt (sternWordIdx_lt_two_pow w))
    (hidx₂ : sternWordIdx w + 1 <
      (PaperLib.sternRowGen ((0, 1) : ℤ × ℤ) (1, 0) w.length).length := by
      rw [PaperLib.length_sternRowGen]; have := sternWordIdx_lt_two_pow w; omega) :
    Int.sternBrocotInterval w =
      ((PaperLib.sternRowGen ((0, 1) : ℤ × ℤ) (1, 0) w.length)[sternWordIdx w]'hidx₁,
       (PaperLib.sternRowGen ((0, 1) : ℤ × ℤ) (1, 0) w.length)[sternWordIdx w + 1]'hidx₂) := by
  induction w with
  | nil => simp [PaperLib.sternRowGen_zero, Int.posRatFareyInterval_def]
  | cons b w ih =>
    have hlt := sternWordIdx_lt_two_pow w
    have ih' := ih (by rw [PaperLib.length_sternRowGen]; omega)
      (by rw [PaperLib.length_sternRowGen]; omega)
    cases b
    · rw [Int.sternBrocotInterval_false_cons, ih', Int.fareyLeftSubinterval_def,
        Int.fareyMediant_def]
      exact Prod.ext
        (PaperLib.sternRowGen_getElem_two_mul ((0, 1) : ℤ × ℤ) (1, 0) _ _ hlt.le _).symm
        (PaperLib.sternRowGen_getElem_two_mul_add_one ((0, 1) : ℤ × ℤ) (1, 0) _ _ hlt _).symm
    · rw [Int.sternBrocotInterval_true_cons, ih', Int.fareyRightSubinterval_def,
        Int.fareyMediant_def]
      refine Prod.ext
        (PaperLib.sternRowGen_getElem_two_mul_add_one ((0, 1) : ℤ × ℤ) (1, 0) _ _ hlt _).symm ?_
      have harg : sternWordIdx (true :: w) + 1 = 2 * (sternWordIdx w + 1) := by
        rw [sternWordIdx_true_cons]; omega
      have hstep := PaperLib.sternRowGen_getElem_two_mul ((0, 1) : ℤ × ℤ) (1, 0) w.length
        (sternWordIdx w + 1) (by omega)
        (by rw [PaperLib.length_sternRowGen, pow_succ']; omega)
      simp only [List.length_cons]; simpa only [harg] using hstep.symm

/-- Identification of `PaperLib.Int.sternBrocotPair w` with the odd-indexed entry
`(PaperLib.sternRowGen ((0, 1) : ℤ × ℤ) (1, 0) (w.length + 1))[2 * sternWordIdx w + 1]`. -/
theorem sternBrocotPair_eq_sternRowGen (w : List Bool)
    (hidx : 2 * sternWordIdx w + 1 <
      (PaperLib.sternRowGen ((0, 1) : ℤ × ℤ) (1, 0) (w.length + 1)).length := by
      rw [PaperLib.length_sternRowGen, pow_succ']; have := sternWordIdx_lt_two_pow w; omega) :
    Int.sternBrocotPair w =
      (PaperLib.sternRowGen ((0, 1) : ℤ × ℤ) (1, 0) (w.length + 1))[2 * sternWordIdx w + 1]'hidx :=
  by
  have hlt := sternWordIdx_lt_two_pow w
  rw [Int.sternBrocotPair_def, Int.fareyMediant_def, sternBrocotInterval_eq_sternRowGen w
    (by rw [PaperLib.length_sternRowGen]; omega) (by rw [PaperLib.length_sternRowGen]; omega)]
  exact (PaperLib.sternRowGen_getElem_two_mul_add_one ((0, 1) : ℤ × ℤ) (1, 0) w.length
    (sternWordIdx w) hlt hidx).symm

/-- Explicit `PaperLib.Nat.fusc` formula for `PaperLib.Int.sternBrocotPair w`:
`PaperLib.Int.sternBrocotPair w = (PaperLib.Nat.fusc (2 * k + 1),`
`PaperLib.Nat.fusc (2 ^ (w.length + 1) - (2 * k + 1)))` where `k = PaperLib.Nat.sternWordIdx w`. -/
theorem sternBrocotPair_eq_fusc (w : List Bool) :
    Int.sternBrocotPair w =
      ((PaperLib.Nat.fusc (2 * sternWordIdx w + 1) : ℤ),
       (PaperLib.Nat.fusc (2 ^ (w.length + 1) - (2 * sternWordIdx w + 1)) : ℤ)) := by
  have hlt := sternWordIdx_lt_two_pow w
  rw [sternBrocotPair_eq_sternRowGen w,
    PaperLib.sternRowGen_getElem_linear ((0, 1) : ℤ × ℤ) (1, 0)
      (w.length + 1) (2 * sternWordIdx w + 1) (by rw [pow_succ']; omega)
      (by rw [PaperLib.length_sternRowGen, pow_succ']; omega)]
  ext <;> simp

end PaperLib.Nat

namespace PaperLib.Rat

open _root_.Rat

/-! ### Stern–Brocot Valuation, Ordering, Injectivity, and Euclidean Descent -/

/-- Evaluation of a binary path `w : List Bool` at the corresponding positive rational in the
Stern–Brocot tree. -/
@[expose] def sternBrocotVal (w : List Bool) : {q : ℚ // 0 < q} :=
  ⟨Int.pairToRat (Int.sternBrocotPair w), div_pos
    (Int.cast_pos.mpr (Int.sternBrocotPair_fst_pos w))
    (Int.cast_pos.mpr (Int.sternBrocotPair_snd_pos w))⟩

/-- Underlying rational value of `PaperLib.Rat.sternBrocotVal w`. -/
lemma coe_sternBrocotVal (w : List Bool) :
    (sternBrocotVal w : ℚ) = Int.pairToRat (Int.sternBrocotPair w) := rfl

/-- Canonical reduced integer pair of `PaperLib.Rat.sternBrocotVal w` equals
`PaperLib.Int.sternBrocotPair w`. -/
@[simp, grind =] theorem reducedPair_sternBrocotVal (w : List Bool) :
    (sternBrocotVal w).val.reducedPair = Int.sternBrocotPair w := by
  rw [coe_sternBrocotVal]
  exact reducedPair_pairToRat (Int.sternBrocotPair_snd_pos w) (Int.gcd_sternBrocotPair_eq_one w)

/-- Canonical reduced numerator of `PaperLib.Rat.sternBrocotVal w`. -/
@[simp, grind =] theorem num_sternBrocotVal (w : List Bool) :
    (sternBrocotVal w).val.num = (Int.sternBrocotPair w).1 := by
  simpa only [reducedPair_fst] using congrArg Prod.fst (reducedPair_sternBrocotVal w)

/-- Canonical reduced denominator (cast to `ℤ`) of `PaperLib.Rat.sternBrocotVal w`. -/
@[simp, grind =] theorem den_sternBrocotVal (w : List Bool) :
    ((sternBrocotVal w).val.den : ℤ) = (Int.sternBrocotPair w).2 := by
  simpa only [reducedPair_snd] using congrArg Prod.snd (reducedPair_sternBrocotVal w)

/-- Root evaluation `PaperLib.Rat.sternBrocotVal [] = ⟨1, one_pos⟩`. -/
@[simp, grind =] lemma sternBrocotVal_nil : sternBrocotVal [] = ⟨1, one_pos⟩ := by
  ext; simp [coe_sternBrocotVal]

/-- Left-child evaluation `PaperLib.Rat.sternBrocotVal [false] = ⟨1 / 2, _⟩`. -/
lemma sternBrocotVal_singleton_false : sternBrocotVal [false] = ⟨1 / 2, by norm_num⟩ := by
  ext; simp [coe_sternBrocotVal, Int.pairToRat_def]

/-- Right-child evaluation `PaperLib.Rat.sternBrocotVal [true] = ⟨2, _⟩`. -/
lemma sternBrocotVal_singleton_true : sternBrocotVal [true] = ⟨2, by norm_num⟩ := by
  ext; simp [coe_sternBrocotVal, Int.pairToRat_def]

private def InStrictBracket (J : (ℤ × ℤ) × (ℤ × ℤ)) (q : ℚ) : Prop :=
  J.1.1 * (q.den : ℤ) < q.num * J.1.2 ∧ q.num * J.2.2 < J.2.1 * (q.den : ℤ)

private lemma inStrictBracket_self (w : List Bool) :
    InStrictBracket (Int.sternBrocotInterval w) (sternBrocotVal w).val := by
  have hdet := Int.areFareyNeighbors_iff.mp (Int.areFareyNeighbors_sternBrocotInterval w)
  rw [InStrictBracket, num_sternBrocotVal, den_sternBrocotVal, Int.sternBrocotPair_def,
    Int.fareyMediant_fst, Int.fareyMediant_snd]
  set p₁ := (Int.sternBrocotInterval w).1.1; set q₁ := (Int.sternBrocotInterval w).1.2
  set p₂ := (Int.sternBrocotInterval w).2.1; set q₂ := (Int.sternBrocotInterval w).2.2
  have _h1 : (p₁ + p₂) * q₁ - p₁ * (q₁ + q₂) = 1 := by linear_combination hdet
  have _h2 : p₂ * (q₁ + q₂) - (p₁ + p₂) * q₂ = 1 := by linear_combination hdet
  exact ⟨by linarith, by linarith⟩

private lemma inStrictBracket_append (p w : List Bool) :
    InStrictBracket (Int.sternBrocotInterval w) (sternBrocotVal (p ++ w)).val := by
  suffices h : ∀ {q : ℚ}, InStrictBracket (Int.sternBrocotInterval (p ++ w)) q →
      InStrictBracket (Int.sternBrocotInterval w) q from h (inStrictBracket_self (p ++ w))
  intro q hq
  induction p with
  | nil => exact hq
  | cons b p ih =>
    cases b <;> rw [List.cons_append, InStrictBracket] at hq
    · rw [Int.sternBrocotInterval_false_cons, Int.fareyLeftSubinterval_fst,
        Int.fareyLeftSubinterval_snd, Int.fareyMediant_fst, Int.fareyMediant_snd] at hq
      exact ih ⟨hq.1, by linarith⟩
    · rw [Int.sternBrocotInterval_true_cons, Int.fareyRightSubinterval_fst,
        Int.fareyRightSubinterval_snd, Int.fareyMediant_fst, Int.fareyMediant_snd] at hq
      exact ih ⟨by linarith, hq.2⟩

/-- Strict left subtree ordering: every descendant `p ++ false :: w` in the left subtree of `w`
evaluates strictly below `sternBrocotVal w`. -/
theorem sternBrocotVal_append_false_lt (p w : List Bool) :
    sternBrocotVal (p ++ false :: w) < sternBrocotVal w := by
  have hbr := inStrictBracket_append p (false :: w)
  rw [InStrictBracket, Int.sternBrocotInterval_false_cons, Int.fareyLeftSubinterval_snd,
    ← Int.sternBrocotPair_def, ← num_sternBrocotVal, ← den_sternBrocotVal] at hbr
  change (sternBrocotVal (p ++ false :: w)).val < (sternBrocotVal w).val
  rw [Rat.lt_iff]; exact hbr.2

/-- Strict right subtree ordering: every descendant `p ++ true :: w` in the right subtree of `w`
evaluates strictly above `sternBrocotVal w`. -/
theorem lt_sternBrocotVal_append_true (p w : List Bool) :
    sternBrocotVal w < sternBrocotVal (p ++ true :: w) := by
  have hbr := inStrictBracket_append p (true :: w)
  rw [InStrictBracket, Int.sternBrocotInterval_true_cons, Int.fareyRightSubinterval_fst,
    ← Int.sternBrocotPair_def, ← num_sternBrocotVal, ← den_sternBrocotVal] at hbr
  change (sternBrocotVal w).val < (sternBrocotVal (p ++ true :: w)).val
  rw [Rat.lt_iff]; exact hbr.1

/-- Strict left bracket endpoint ordering: every descendant `p ++ w` is strictly larger than the
left endpoint `Int.pairToRat (PaperLib.Int.sternBrocotInterval w).1`. -/
theorem pairToRat_left_lt_sternBrocotVal_append (p w : List Bool) :
    Int.pairToRat (Int.sternBrocotInterval w).1 < (sternBrocotVal (p ++ w)).val := by
  have hd := (Int.isPosRatBracket_sternBrocotInterval w).left_snd_pos
  set r := (sternBrocotVal (p ++ w)).val
  rw [Int.pairToRat_def, ← r.num_div_den,
    div_lt_div_iff₀ (Int.cast_pos.mpr hd) (Nat.cast_pos.mpr r.den_pos)]
  exact_mod_cast (inStrictBracket_append p w).1

/-- Strict right bracket endpoint ordering: whenever `(PaperLib.Int.sternBrocotInterval w).2 ≠`
`(1, 0)`, every descendant `p ++ w` is strictly smaller than
`Int.pairToRat (PaperLib.Int.sternBrocotInterval w).2`. -/
theorem sternBrocotVal_append_lt_pairToRat_right (p w : List Bool)
    (hne : (Int.sternBrocotInterval w).2 ≠ (1, 0)) :
    (sternBrocotVal (p ++ w)).val < Int.pairToRat (Int.sternBrocotInterval w).2 := by
  have hd := (Int.isPosRatBracket_sternBrocotInterval w).right_snd_pos_of_ne hne
  set r := (sternBrocotVal (p ++ w)).val
  rw [Int.pairToRat_def, ← r.num_div_den,
    div_lt_div_iff₀ (Nat.cast_pos.mpr r.den_pos) (Int.cast_pos.mpr hd)]
  exact_mod_cast (inStrictBracket_append p w).2

private lemma list_prefix_dichotomy {α : Type*} (x y : List α) :
    x = y ∨ (∃ b s, y = x ++ b :: s) ∨ (∃ b s, x = y ++ b :: s) ∨
      (∃ w b₁ b₂ s₁ s₂, b₁ ≠ b₂ ∧ x = w ++ b₁ :: s₁ ∧ y = w ++ b₂ :: s₂) := by
  induction x generalizing y with
  | nil => cases y with | nil => exact .inl rfl | cons b s => exact .inr (.inl ⟨b, s, rfl⟩)
  | cons a x' ih =>
    cases y with
    | nil => exact .inr (.inr (.inl ⟨a, x', rfl⟩))
    | cons b y' =>
      rcases eq_or_ne a b with rfl | hab
      · rcases ih y' with rfl | ⟨c, s, h⟩ | ⟨c, s, h⟩ | ⟨w, c₁, c₂, s₁, s₂, hne, hx, hy⟩
        · exact .inl rfl
        · exact .inr (.inl ⟨c, s, by simp [h]⟩)
        · exact .inr (.inr (.inl ⟨c, s, by simp [h]⟩))
        · exact .inr (.inr (.inr ⟨a :: w, c₁, c₂, s₁, s₂, hne, by simp [hx], by simp [hy]⟩))
      · exact .inr (.inr (.inr ⟨[], a, b, x', y', hab, rfl, rfl⟩))

private lemma list_suffix_dichotomy {α : Type*} (u v : List α) :
    u = v ∨ (∃ p b, v = p ++ b :: u) ∨ (∃ p b, u = p ++ b :: v) ∨
      (∃ w p₁ p₂ b₁ b₂, b₁ ≠ b₂ ∧ u = p₁ ++ b₁ :: w ∧ v = p₂ ++ b₂ :: w) := by
  rcases list_prefix_dichotomy u.reverse v.reverse with h | ⟨b, s, h⟩ | ⟨b, s, h⟩ |
      ⟨w, b₁, b₂, s₁, s₂, hne, hu, hv⟩
  · exact .inl (List.reverse_inj.mp h)
  · exact .inr (.inl ⟨s.reverse, b, by simpa [List.append_assoc] using congrArg List.reverse h⟩)
  · exact .inr (.inr (.inl ⟨s.reverse, b,
      by simpa [List.append_assoc] using congrArg List.reverse h⟩))
  · exact .inr (.inr (.inr ⟨w.reverse, s₁.reverse, s₂.reverse, b₁, b₂, hne,
      by simpa [List.append_assoc] using congrArg List.reverse hu,
      by simpa [List.append_assoc] using congrArg List.reverse hv⟩))

/-- Injectivity of the Stern–Brocot evaluation map `PaperLib.Rat.sternBrocotVal` on `List Bool`. -/
theorem sternBrocotVal_injective : Function.Injective sternBrocotVal := by
  intro u v huv
  rcases list_suffix_dichotomy u v with rfl | ⟨p, b, rfl⟩ | ⟨p, b, rfl⟩ |
      ⟨w, p₁, p₂, b₁, b₂, hne, rfl, rfl⟩
  · rfl
  · cases b <;> [exact absurd huv (sternBrocotVal_append_false_lt p u).ne';
      exact absurd huv (lt_sternBrocotVal_append_true p u).ne]
  · cases b <;> [exact absurd huv (sternBrocotVal_append_false_lt p v).ne;
      exact absurd huv (lt_sternBrocotVal_append_true p v).ne']
  · cases b₁ <;> cases b₂ <;> [exact absurd rfl hne;
      exact absurd huv ((sternBrocotVal_append_false_lt p₁ w).trans
        (lt_sternBrocotVal_append_true p₂ w)).ne;
      exact absurd huv ((sternBrocotVal_append_false_lt p₂ w).trans
        (lt_sternBrocotVal_append_true p₁ w)).ne';
      exact absurd rfl hne]

private lemma bracket_coord_sum_ge_length_add_two (w : List Bool) :
    (w.length : ℤ) + 2 ≤ (Int.sternBrocotInterval w).1.1 + (Int.sternBrocotInterval w).1.2 +
      (Int.sternBrocotInterval w).2.1 + (Int.sternBrocotInterval w).2.2 := by
  induction w with
  | nil => simp [Int.posRatFareyInterval_fst, Int.posRatFareyInterval_snd]
  | cons b w ih =>
    have hbr := Int.isPosRatBracket_sternBrocotInterval w
    have h1 := hbr.left_fst_nonneg; have h2 := hbr.left_snd_pos
    have h3 := hbr.right_fst_pos; have h4 := hbr.right_snd_nonneg
    cases b <;> simp only [List.length_cons, Int.sternBrocotInterval_false_cons,
      Int.sternBrocotInterval_true_cons, Int.fareyLeftSubinterval_fst, Int.fareyLeftSubinterval_snd,
      Int.fareyRightSubinterval_fst, Int.fareyRightSubinterval_snd, Int.fareyMediant_fst,
      Int.fareyMediant_snd] <;> push_cast <;> linarith

private lemma sternBrocot_descent (q : {q : ℚ // 0 < q}) :
    ∀ N : ℕ, ∀ w : List Bool,
      let a : ℤ := q.val.num; let b : ℤ := (q.val.den : ℤ); let J := Int.sternBrocotInterval w
      let u := a * J.1.2 - J.1.1 * b; let v := J.2.1 * b - a * J.2.2
      0 < u → 0 < v → (u + v).natAbs = N →
      ∃ w' : List Bool, sternBrocotVal w' = q ∧ w'.length + 2 ≤ q.val.num.natAbs + q.val.den := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro w a b J u v hu hv hN
    have hbr := Int.isPosRatBracket_sternBrocotInterval w
    have hdet := Int.areFareyNeighbors_iff.mp hbr.areFareyNeighbors
    have hsum : (J.2.1 + J.2.2) * u + (J.1.1 + J.1.2) * v = a + b := by
      linear_combination (a + b) * hdet
    rcases lt_trichotomy u v with huv | huv | huv
    · have hu' : a * (Int.sternBrocotInterval (false :: w)).1.2 -
          (Int.sternBrocotInterval (false :: w)).1.1 * b = u := by simp [J, u]
      have hv' : (Int.sternBrocotInterval (false :: w)).2.1 * b -
          a * (Int.sternBrocotInterval (false :: w)).2.2 = v - u := by
        simp only [Int.sternBrocotInterval_false_cons, Int.fareyLeftSubinterval_snd,
          Int.fareyMediant_fst, Int.fareyMediant_snd, u, v, J]; ring
      exact ih _ (by rw [hu', hv']; omega) (false :: w) (hu' ▸ hu) (by rw [hv']; omega) rfl
    · have hcross : (Int.sternBrocotPair w).1 * b = a * (Int.sternBrocotPair w).2 := by
        rw [Int.sternBrocotPair_def, Int.fareyMediant_fst, Int.fareyMediant_snd]
        change (J.1.1 + J.2.1) * b = a * (J.1.2 + J.2.2); linarith
      have heq_val : sternBrocotVal w = q := by
        ext; rw [coe_sternBrocotVal, Int.pairToRat_def, ← q.val.num_div_den, div_eq_div_iff
          (Int.cast_ne_zero.mpr (Int.sternBrocotPair_snd_pos w).ne')
          (Int.cast_ne_zero.mpr (Int.natCast_ne_zero.mpr q.val.den_pos.ne'))]
        exact_mod_cast hcross
      have h1 := add_nonneg hbr.left_fst_nonneg hbr.left_snd_pos.le
      have h2 := add_nonneg hbr.right_fst_pos.le hbr.right_snd_nonneg
      have hboundZ : (w.length : ℤ) + 2 ≤ (q.val.num.natAbs : ℤ) + (q.val.den : ℤ) := by
        have hlen := bracket_coord_sum_ge_length_add_two w
        change (w.length : ℤ) + 2 ≤ J.1.1 + J.1.2 + J.2.1 + J.2.2 at hlen
        rw [Int.natAbs_of_nonneg (Rat.num_pos.mpr q.property).le,
          ← show (b : ℤ) = (q.val.den : ℤ) from rfl, ← hsum]; nlinarith
      exact ⟨w, heq_val, by exact_mod_cast hboundZ⟩
    · have hu' : a * (Int.sternBrocotInterval (true :: w)).1.2 -
          (Int.sternBrocotInterval (true :: w)).1.1 * b = u - v := by
        simp only [Int.sternBrocotInterval_true_cons, Int.fareyRightSubinterval_fst,
          Int.fareyMediant_fst, Int.fareyMediant_snd, u, v, J]; ring
      have hv' : (Int.sternBrocotInterval (true :: w)).2.1 * b -
          a * (Int.sternBrocotInterval (true :: w)).2.2 = v := by simp [J, v]
      exact ih _ (by rw [hu', hv']; omega) (true :: w) (by rw [hu']; omega) (hv' ▸ hv) rfl

/-- Surjectivity of `PaperLib.Rat.sternBrocotVal` onto positive rationals `{q : ℚ // 0 < q}`,
with the exact Euclidean step bound `w.length + 2 ≤ q.1.num.natAbs + q.1.den`. -/
theorem exists_sternBrocotVal_eq (q : {q : ℚ // 0 < q}) :
    ∃ w : List Bool, sternBrocotVal w = q ∧ w.length + 2 ≤ q.val.num.natAbs + q.val.den := by
  refine sternBrocot_descent q _ [] ?_ ?_ rfl
  · simpa [Int.posRatFareyInterval_fst] using Rat.num_pos.mpr q.property
  · simpa [Int.posRatFareyInterval_snd] using Int.natCast_pos.mpr q.val.den_pos

/-- Canonical Stern–Brocot bijection `List Bool ≃ {q : ℚ // 0 < q}` between finite binary words
and positive rational numbers. -/
@[expose] noncomputable def sternBrocotEquiv : List Bool ≃ {q : ℚ // 0 < q} :=
  Equiv.ofBijective sternBrocotVal
    ⟨sternBrocotVal_injective, fun q ↦ let ⟨w, hw, _⟩ := exists_sternBrocotVal_eq q; ⟨w, hw⟩⟩

/-- Forward evaluation of `PaperLib.Rat.sternBrocotEquiv` agrees with
`PaperLib.Rat.sternBrocotVal`. -/
@[simp, grind =] lemma sternBrocotEquiv_apply (w : List Bool) :
    sternBrocotEquiv w = sternBrocotVal w := rfl

/-- Evaluating `PaperLib.Rat.sternBrocotVal` at `sternBrocotEquiv.symm q` recovers `q`. -/
@[simp, grind =] lemma sternBrocotEquiv_symm_apply_eq (q : {q : ℚ // 0 < q}) :
    sternBrocotVal (sternBrocotEquiv.symm q) = q := sternBrocotEquiv.apply_symm_apply q

/-- Applying `sternBrocotEquiv.symm` to `sternBrocotVal w` recovers `w`. -/
@[simp, grind =] lemma sternBrocotEquiv_symm_sternBrocotVal (w : List Bool) :
    sternBrocotEquiv.symm (sternBrocotVal w) = w := sternBrocotEquiv.symm_apply_apply w

/-- Exact depth bound on the Stern–Brocot binary word of `q : {q : ℚ // 0 < q}`:
`(sternBrocotEquiv.symm q).length + 2 ≤ q.1.num.natAbs + q.1.den`. -/
theorem length_sternBrocotEquiv_symm_add_two_le (q : {q : ℚ // 0 < q}) :
    (sternBrocotEquiv.symm q).length + 2 ≤ q.val.num.natAbs + q.val.den := by
  obtain ⟨w, hw, hlen⟩ := exists_sternBrocotVal_eq q
  rwa [show sternBrocotEquiv.symm q = w by rw [← hw, sternBrocotEquiv_symm_sternBrocotVal]]

/-! ### Stern–Brocot Graph, Rooted Tree Structure, Children, and Ancestor Brackets -/

/-- The Stern–Brocot graph on positive rationals `{q : ℚ // 0 < q}`, induced by pulling back
`SimpleGraph.binaryTreeGraph` along `sternBrocotEquiv.symm`. -/
@[expose] noncomputable def sternBrocotGraph : SimpleGraph {q : ℚ // 0 < q} :=
  SimpleGraph.comap sternBrocotEquiv.symm SimpleGraph.binaryTreeGraph

/-- Definitional unfolding of `PaperLib.Rat.sternBrocotGraph`. -/
lemma sternBrocotGraph_def :
    sternBrocotGraph = SimpleGraph.comap sternBrocotEquiv.symm SimpleGraph.binaryTreeGraph := rfl

/-- Adjacency characterization for `PaperLib.Rat.sternBrocotGraph`. -/
@[grind =] theorem sternBrocotGraph_adj_iff (p q : {q : ℚ // 0 < q}) :
    sternBrocotGraph.Adj p q ↔
      (∃ b : Bool, sternBrocotEquiv.symm p = b :: sternBrocotEquiv.symm q) ∨
        (∃ b : Bool, sternBrocotEquiv.symm q = b :: sternBrocotEquiv.symm p) := by
  rw [sternBrocotGraph_def, SimpleGraph.comap_adj, SimpleGraph.binaryTreeGraph_adj]

/-- Canonical graph isomorphism `PaperLib.Rat.sternBrocotGraph ≃g SimpleGraph.binaryTreeGraph`. -/
@[expose] noncomputable def sternBrocotGraphIso : sternBrocotGraph ≃g SimpleGraph.binaryTreeGraph :=
  SimpleGraph.Iso.comap sternBrocotEquiv.symm SimpleGraph.binaryTreeGraph

/-- Evaluation of `PaperLib.Rat.sternBrocotGraphIso` agrees with `sternBrocotEquiv.symm`. -/
@[simp, grind =] lemma sternBrocotGraphIso_apply (q : {q : ℚ // 0 < q}) :
    sternBrocotGraphIso q = sternBrocotEquiv.symm q := rfl

/-- Inverse evaluation of `PaperLib.Rat.sternBrocotGraphIso` agrees with `sternBrocotEquiv`. -/
@[simp, grind =] lemma sternBrocotGraphIso_symm_apply (w : List Bool) :
    sternBrocotGraphIso.symm w = sternBrocotEquiv w := rfl

/-- The Stern–Brocot graph on positive rationals is a tree. -/
theorem isTree_sternBrocotGraph : sternBrocotGraph.IsTree :=
  sternBrocotGraphIso.isTree_iff.mpr SimpleGraph.binaryTreeGraph_isTree

/-- Every positive rational has finite degree (at most three neighbors) in
`PaperLib.Rat.sternBrocotGraph`. -/
theorem sternBrocotGraph_neighborSet_finite (q : {q : ℚ // 0 < q}) :
    (sternBrocotGraph.neighborSet q).Finite := by
  rw [sternBrocotGraph_def, SimpleGraph.neighborSet_comap]
  exact (SimpleGraph.binaryTreeGraph_neighborSet_finite (sternBrocotEquiv.symm q)).preimage
    sternBrocotEquiv.symm.injective.injOn

/-- The left child of `q : {q : ℚ // 0 < q}` in the Stern–Brocot tree. -/
@[expose] noncomputable def sternBrocotLeftChild (q : {q : ℚ // 0 < q}) : {q : ℚ // 0 < q} :=
  sternBrocotVal (false :: sternBrocotEquiv.symm q)

/-- The right child of `q : {q : ℚ // 0 < q}` in the Stern–Brocot tree. -/
@[expose] noncomputable def sternBrocotRightChild (q : {q : ℚ // 0 < q}) : {q : ℚ // 0 < q} :=
  sternBrocotVal (true :: sternBrocotEquiv.symm q)

/-- Definitional unfolding of `PaperLib.Rat.sternBrocotLeftChild`. -/
lemma sternBrocotLeftChild_def (q : {q : ℚ // 0 < q}) :
    sternBrocotLeftChild q = sternBrocotVal (false :: sternBrocotEquiv.symm q) := rfl

/-- Definitional unfolding of `PaperLib.Rat.sternBrocotRightChild`. -/
lemma sternBrocotRightChild_def (q : {q : ℚ // 0 < q}) :
    sternBrocotRightChild q = sternBrocotVal (true :: sternBrocotEquiv.symm q) := rfl

/-- Binary word of `PaperLib.Rat.sternBrocotLeftChild q`. -/
@[simp, grind =] lemma sternBrocotEquiv_symm_sternBrocotLeftChild (q : {q : ℚ // 0 < q}) :
    sternBrocotEquiv.symm (sternBrocotLeftChild q) = false :: sternBrocotEquiv.symm q := by
  rw [sternBrocotLeftChild_def, sternBrocotEquiv_symm_sternBrocotVal]

/-- Binary word of `PaperLib.Rat.sternBrocotRightChild q`. -/
@[simp, grind =] lemma sternBrocotEquiv_symm_sternBrocotRightChild (q : {q : ℚ // 0 < q}) :
    sternBrocotEquiv.symm (sternBrocotRightChild q) = true :: sternBrocotEquiv.symm q := by
  rw [sternBrocotRightChild_def, sternBrocotEquiv_symm_sternBrocotVal]

/-- Strict ordering `sternBrocotLeftChild q < q` for every `q : {q : ℚ // 0 < q}`. -/
theorem sternBrocotLeftChild_lt (q : {q : ℚ // 0 < q}) : sternBrocotLeftChild q < q := by
  conv_rhs => rw [← sternBrocotEquiv_symm_apply_eq q]
  exact sternBrocotVal_append_false_lt [] (sternBrocotEquiv.symm q)

/-- Strict ordering `q < sternBrocotRightChild q` for every `q : {q : ℚ // 0 < q}`. -/
theorem lt_sternBrocotRightChild (q : {q : ℚ // 0 < q}) : q < sternBrocotRightChild q := by
  conv_lhs => rw [← sternBrocotEquiv_symm_apply_eq q]
  exact lt_sternBrocotVal_append_true [] (sternBrocotEquiv.symm q)

/-- Adjacency in `PaperLib.Rat.sternBrocotGraph` holds if and only if one vertex is the left or
right child of the other. -/
theorem sternBrocotGraph_adj_iff_child (p q : {q : ℚ // 0 < q}) :
    sternBrocotGraph.Adj p q ↔ q = sternBrocotLeftChild p ∨ q = sternBrocotRightChild p ∨
      p = sternBrocotLeftChild q ∨ p = sternBrocotRightChild q := by
  rw [sternBrocotGraph_adj_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨b, hb⟩ | ⟨b, hb⟩) <;> cases b
    · exact .inr (.inr (.inl (sternBrocotEquiv.symm.injective (by simp [hb]))))
    · exact .inr (.inr (.inr (sternBrocotEquiv.symm.injective (by simp [hb]))))
    · exact .inl (sternBrocotEquiv.symm.injective (by simp [hb]))
    · exact .inr (.inl (sternBrocotEquiv.symm.injective (by simp [hb])))
  · rintro (rfl | rfl | rfl | rfl) <;>
      [exact .inr ⟨false, by simp⟩; exact .inr ⟨true, by simp⟩;
        exact .inl ⟨false, by simp⟩; exact .inl ⟨true, by simp⟩]

private def binaryTreeWalkNil : ∀ v : List Bool, SimpleGraph.binaryTreeGraph.Walk [] v
  | [] => .nil
  | b :: v' =>
    (binaryTreeWalkNil v').concat ((SimpleGraph.binaryTreeGraph_adj _ _).mpr (Or.inr ⟨b, rfl⟩))

private lemma mem_support_binaryTreeWalkNil (u v : List Bool) :
    u ∈ (binaryTreeWalkNil v).support ↔ u <:+ v := by
  induction v with
  | nil => simp [binaryTreeWalkNil]
  | cons b v' ih =>
    rw [binaryTreeWalkNil, SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton, ih]
    refine ⟨fun h ↦ h.elim (fun s ↦ s.trans (List.suffix_cons b v')) (· ▸ List.suffix_refl _), ?_⟩
    rintro ⟨p, hp⟩
    cases p with
    | nil => exact .inr (by simpa using hp)
    | cons c p' => rw [List.cons_append, List.cons.injEq] at hp; exact .inl ⟨p', hp.2⟩

private lemma isPath_binaryTreeWalkNil (v : List Bool) : (binaryTreeWalkNil v).IsPath := by
  induction v with
  | nil => simp [binaryTreeWalkNil]
  | cons b v' ih =>
    refine SimpleGraph.Walk.IsPath.concat ih (fun hmem ↦ ?_) _
    have hle := ((mem_support_binaryTreeWalkNil (b :: v') v').mp hmem).length_le
    simp only [List.length_cons] at hle; omega

private lemma binaryTreeGraph_isAncestor_iff_suffix (u v : List Bool) :
    SimpleGraph.binaryTreeGraph_isTree.IsAncestor [] u v ↔ u <:+ v := by
  rw [SimpleGraph.IsTree.isAncestor_def,
    ← SimpleGraph.binaryTreeGraph_isTree.uniquePath_eq_of_isPath (isPath_binaryTreeWalkNil v),
    mem_support_binaryTreeWalkNil]

/-- Ancestor characterization in `PaperLib.Rat.sternBrocotGraph` rooted at `⟨1, one_pos⟩`: `p` is
an ancestor of `q` if and only if `sternBrocotEquiv.symm p` is a suffix of
`sternBrocotEquiv.symm q`. -/
theorem isAncestor_sternBrocotGraph_iff_suffix (p q : {q : ℚ // 0 < q}) :
    isTree_sternBrocotGraph.IsAncestor ⟨1, one_pos⟩ p q ↔
      sternBrocotEquiv.symm p <:+ sternBrocotEquiv.symm q := by
  have hroot : sternBrocotEquiv.symm ⟨1, one_pos⟩ = [] := by
    rw [← sternBrocotVal_nil, sternBrocotEquiv_symm_sternBrocotVal]
  have hd (x y : {q : ℚ // 0 < q}) : sternBrocotGraph.dist x y =
      SimpleGraph.binaryTreeGraph.dist (sternBrocotEquiv.symm x) (sternBrocotEquiv.symm y) :=
    (sternBrocotGraphIso.dist_eq x y).symm
  rw [SimpleGraph.IsTree.isAncestor_iff_dist_add_dist_eq, hd, hd, hd, hroot,
    ← SimpleGraph.binaryTreeGraph_isTree.isAncestor_iff_dist_add_dist_eq,
    binaryTreeGraph_isAncestor_iff_suffix]

/-- Every left child `sternBrocotLeftChild q` is a child of `q` in the rooted Stern–Brocot tree
`(sternBrocotGraph, ⟨1, one_pos⟩)`. -/
theorem isChild_sternBrocotLeftChild (q : {q : ℚ // 0 < q}) :
    isTree_sternBrocotGraph.IsChild ⟨1, one_pos⟩ q (sternBrocotLeftChild q) := by
  rw [SimpleGraph.IsTree.isChild_def, sternBrocotGraph_adj_iff,
    isAncestor_sternBrocotGraph_iff_suffix, sternBrocotEquiv_symm_sternBrocotLeftChild]
  exact ⟨.inr ⟨false, rfl⟩, List.suffix_cons false (sternBrocotEquiv.symm q)⟩

/-- Every right child `sternBrocotRightChild q` is a child of `q` in the rooted Stern–Brocot tree
`(sternBrocotGraph, ⟨1, one_pos⟩)`. -/
theorem isChild_sternBrocotRightChild (q : {q : ℚ // 0 < q}) :
    isTree_sternBrocotGraph.IsChild ⟨1, one_pos⟩ q (sternBrocotRightChild q) := by
  rw [SimpleGraph.IsTree.isChild_def, sternBrocotGraph_adj_iff,
    isAncestor_sternBrocotGraph_iff_suffix, sternBrocotEquiv_symm_sternBrocotRightChild]
  exact ⟨.inr ⟨true, rfl⟩, List.suffix_cons true (sternBrocotEquiv.symm q)⟩

/-- Characterization of children in `(sternBrocotGraph, ⟨1, one_pos⟩)` via `sternBrocotLeftChild`
and `sternBrocotRightChild`. -/
theorem isChild_sternBrocotGraph_iff (p q : {q : ℚ // 0 < q}) :
    isTree_sternBrocotGraph.IsChild ⟨1, one_pos⟩ p q ↔
      q = sternBrocotLeftChild p ∨ q = sternBrocotRightChild p := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun e ↦ e ▸ isChild_sternBrocotLeftChild p)
    (fun e ↦ e ▸ isChild_sternBrocotRightChild p)⟩
  rw [SimpleGraph.IsTree.isChild_def, sternBrocotGraph_adj_iff,
    isAncestor_sternBrocotGraph_iff_suffix] at h
  rcases h.1 with ⟨b, hb⟩ | ⟨b, hb⟩
  · have hlen := h.2.length_le; rw [hb, List.length_cons] at hlen; omega
  · cases b <;> [left; right] <;> exact sternBrocotEquiv.symm.injective (by simp [hb])

private lemma mediant_pairToRat {p₁ p₂ : ℤ × ℤ} (h1 : 0 < p₁.2) (hg1 : p₁.1.gcd p₁.2 = 1)
    (h2 : 0 < p₂.2) (hg2 : p₂.1.gcd p₂.2 = 1) :
    mediant (Int.pairToRat p₁) (Int.pairToRat p₂) = Int.pairToRat (Int.fareyMediant p₁ p₂) := by
  have hr1 : (Int.pairToRat p₁).reducedPair = p₁ := reducedPair_pairToRat h1 hg1
  have hr2 : (Int.pairToRat p₂).reducedPair = p₂ := reducedPair_pairToRat h2 hg2
  have hd1 : ((Int.pairToRat p₁).den : ℚ) = p₁.2 := by
    exact_mod_cast (by simpa using congrArg Prod.snd hr1 : ((Int.pairToRat p₁).den : ℤ) = p₁.2)
  have hd2 : ((Int.pairToRat p₂).den : ℚ) = p₂.2 := by
    exact_mod_cast (by simpa using congrArg Prod.snd hr2 : ((Int.pairToRat p₂).den : ℤ) = p₂.2)
  rw [mediant_def, show (Int.pairToRat p₁).num = p₁.1 by simpa using congrArg Prod.fst hr1,
    show (Int.pairToRat p₂).num = p₂.1 by simpa using congrArg Prod.fst hr2,
    Nat.cast_add, hd1, hd2, Int.pairToRat_def, Int.fareyMediant_fst, Int.fareyMediant_snd]
  push_cast; rfl

/-- The left child `sternBrocotLeftChild q` equals the rational mediant of the left bracket
endpoint `Int.pairToRat (PaperLib.Int.sternBrocotInterval (sternBrocotEquiv.symm q)).1` and
`q.1`. -/
theorem sternBrocotLeftChild_eq_mediant_leftBracket (q : {q : ℚ // 0 < q}) :
    (sternBrocotLeftChild q : ℚ) =
      mediant (Int.pairToRat (Int.sternBrocotInterval (sternBrocotEquiv.symm q)).1) q.val := by
  set w := sternBrocotEquiv.symm q; have hbr := Int.isPosRatBracket_sternBrocotInterval w
  conv_rhs => rw [← sternBrocotEquiv_symm_apply_eq q, coe_sternBrocotVal]
  rw [mediant_pairToRat hbr.left_snd_pos hbr.areFareyNeighbors.gcd_left_eq_one
    (Int.sternBrocotPair_snd_pos w) (Int.gcd_sternBrocotPair_eq_one w),
    sternBrocotLeftChild_def, coe_sternBrocotVal, Int.sternBrocotPair_def,
    Int.sternBrocotInterval_false_cons, Int.fareyLeftSubinterval_fst, Int.fareyLeftSubinterval_snd,
    ← Int.sternBrocotPair_def w]

/-- When the right bracket endpoint
`(PaperLib.Int.sternBrocotInterval (sternBrocotEquiv.symm q)).2` is not `(1, 0)`, the right child
`sternBrocotRightChild q` equals the rational mediant of `q.1` and
`Int.pairToRat (PaperLib.Int.sternBrocotInterval (sternBrocotEquiv.symm q)).2`. -/
theorem sternBrocotRightChild_eq_mediant_rightBracket (q : {q : ℚ // 0 < q})
    (hne : (Int.sternBrocotInterval (sternBrocotEquiv.symm q)).2 ≠ (1, 0)) :
    (sternBrocotRightChild q : ℚ) =
      mediant q.val (Int.pairToRat (Int.sternBrocotInterval (sternBrocotEquiv.symm q)).2) := by
  set w := sternBrocotEquiv.symm q; have hbr := Int.isPosRatBracket_sternBrocotInterval w
  conv_rhs => rw [← sternBrocotEquiv_symm_apply_eq q, coe_sternBrocotVal]
  rw [mediant_pairToRat (Int.sternBrocotPair_snd_pos w) (Int.gcd_sternBrocotPair_eq_one w)
    (hbr.right_snd_pos_of_ne hne) hbr.areFareyNeighbors.gcd_right_eq_one,
    sternBrocotRightChild_def, coe_sternBrocotVal, Int.sternBrocotPair_def,
    Int.sternBrocotInterval_true_cons, Int.fareyRightSubinterval_fst,
    Int.fareyRightSubinterval_snd, ← Int.sternBrocotPair_def w]

/-- Boundary right-child formula: when the right bracket endpoint is `(1, 0)` (at positive
integers), `sternBrocotRightChild q` equals `q + 1`. -/
theorem sternBrocotRightChild_eq_add_one_of_rightBracket_eq (q : {q : ℚ // 0 < q})
    (heq : (Int.sternBrocotInterval (sternBrocotEquiv.symm q)).2 = (1, 0)) :
    (sternBrocotRightChild q : ℚ) = q.val + 1 := by
  set w := sternBrocotEquiv.symm q
  have h12 : (Int.sternBrocotInterval w).1.2 = 1 := by
    have hdet := Int.areFareyNeighbors_iff.mp (Int.areFareyNeighbors_sternBrocotInterval w)
    rw [heq] at hdet; linarith
  have hp2 : (Int.sternBrocotPair w).2 = 1 := by
    rw [Int.sternBrocotPair_def, Int.fareyMediant_snd, heq, h12]; rfl
  have hq_val : (q : ℚ) = Int.pairToRat (Int.sternBrocotPair w) := by
    simpa only [coe_sternBrocotVal] using
      congrArg Subtype.val (sternBrocotEquiv_symm_apply_eq q).symm
  rw [sternBrocotRightChild_def, coe_sternBrocotVal, Int.pairToRat_def, Int.sternBrocotPair_def,
    Int.sternBrocotInterval_true_cons, Int.fareyRightSubinterval_fst,
    Int.fareyRightSubinterval_snd, Int.fareyMediant_fst, Int.fareyMediant_snd,
    ← Int.sternBrocotPair_def w, heq, hq_val, Int.pairToRat_def, hp2]
  push_cast; ring

private lemma isSuffix_cons_iff {α : Type*} {u v : List α} {b : α} :
    u <:+ (b :: v) ↔ u = b :: v ∨ u <:+ v := by
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun h ↦ h.elim (fun e ↦ e ▸ List.suffix_refl _)
    (fun s ↦ s.trans (List.suffix_cons b v))⟩
  cases p with
  | nil => exact .inl (by simpa using hp)
  | cons c p' => rw [List.cons_append, List.cons.injEq] at hp; exact .inr ⟨p', hp.2⟩

private lemma ancestor_not_between_child (b : Bool) (u a : List Bool) (ha : a <:+ u) :
    ¬ (sternBrocotVal u < sternBrocotVal a ∧ sternBrocotVal a < sternBrocotVal (b :: u)) ∧
    ¬ (sternBrocotVal (b :: u) < sternBrocotVal a ∧ sternBrocotVal a < sternBrocotVal u) := by
  rcases ha with ⟨p, hp⟩
  cases p using List.reverseRecOn with
  | nil =>
    simp only [List.nil_append] at hp; subst hp
    exact ⟨fun h ↦ lt_irrefl _ h.1, fun h ↦ lt_irrefl _ h.2⟩
  | append_singleton p' c =>
    have hu : u = p' ++ c :: a := by simpa [List.append_assoc] using hp.symm
    have hbu : b :: u = (b :: p') ++ c :: a := by simp [hu]
    rw [hbu, hu]; cases c
    · exact ⟨fun h ↦ (sternBrocotVal_append_false_lt (b :: p') a).asymm h.2,
        fun h ↦ (sternBrocotVal_append_false_lt p' a).asymm h.2⟩
    · exact ⟨fun h ↦ (lt_sternBrocotVal_append_true p' a).asymm h.1,
        fun h ↦ (lt_sternBrocotVal_append_true (b :: p') a).asymm h.1⟩

private lemma leftBracket_word_properties (w : List Bool)
    (hne : (Int.sternBrocotInterval w).1 ≠ (0, 1)) :
    ∃ lw : List Bool, (sternBrocotVal lw : ℚ) = Int.pairToRat (Int.sternBrocotInterval w).1 ∧
      lw <:+ w ∧ sternBrocotVal lw < sternBrocotVal w ∧ ∀ aw : List Bool, aw <:+ w →
        ¬ (sternBrocotVal lw < sternBrocotVal aw ∧ sternBrocotVal aw < sternBrocotVal w) := by
  induction w with
  | nil => simp at hne
  | cons b w ih =>
    cases b
    · rw [Int.sternBrocotInterval_false_cons, Int.fareyLeftSubinterval_fst] at hne ⊢
      obtain ⟨lw, hval, hsuf, _hlt, hcl⟩ := ih hne
      have hlt' := pairToRat_left_lt_sternBrocotVal_append [] (false :: w)
      rw [List.nil_append, Int.sternBrocotInterval_false_cons, Int.fareyLeftSubinterval_fst,
        ← hval] at hlt'
      refine ⟨lw, hval, hsuf.trans (List.suffix_cons false w), hlt', fun aw haw ⟨hl1, hl2⟩ ↦ ?_⟩
      rcases isSuffix_cons_iff.mp haw with rfl | haw_w
      · exact lt_irrefl _ hl2
      · exact hcl aw haw_w ⟨hl1, hl2.trans (sternBrocotVal_append_false_lt [] w)⟩
    · rw [Int.sternBrocotInterval_true_cons, Int.fareyRightSubinterval_fst,
        ← Int.sternBrocotPair_def]
      refine ⟨w, coe_sternBrocotVal w, List.suffix_cons true w,
        lt_sternBrocotVal_append_true [] w, fun aw haw hbet ↦ ?_⟩
      rcases isSuffix_cons_iff.mp haw with rfl | haw_w
      · exact lt_irrefl _ hbet.2
      · exact (ancestor_not_between_child true w aw haw_w).1 hbet

private lemma rightBracket_word_properties (w : List Bool)
    (hne : (Int.sternBrocotInterval w).2 ≠ (1, 0)) :
    ∃ rw_ : List Bool, (sternBrocotVal rw_ : ℚ) = Int.pairToRat (Int.sternBrocotInterval w).2 ∧
      rw_ <:+ w ∧ sternBrocotVal w < sternBrocotVal rw_ ∧ ∀ aw : List Bool, aw <:+ w →
        ¬ (sternBrocotVal w < sternBrocotVal aw ∧ sternBrocotVal aw < sternBrocotVal rw_) := by
  induction w with
  | nil => simp at hne
  | cons b w ih =>
    cases b
    · rw [Int.sternBrocotInterval_false_cons, Int.fareyLeftSubinterval_snd,
        ← Int.sternBrocotPair_def]
      refine ⟨w, coe_sternBrocotVal w, List.suffix_cons false w,
        sternBrocotVal_append_false_lt [] w, fun aw haw hbet ↦ ?_⟩
      rcases isSuffix_cons_iff.mp haw with rfl | haw_w
      · exact lt_irrefl _ hbet.1
      · exact (ancestor_not_between_child false w aw haw_w).2 hbet
    · rw [Int.sternBrocotInterval_true_cons, Int.fareyRightSubinterval_snd] at hne ⊢
      obtain ⟨rw_, hval, hsuf, _hlt, hcl⟩ := ih hne
      have hlt' := sternBrocotVal_append_lt_pairToRat_right [] (true :: w) (by
        simpa [Int.sternBrocotInterval_true_cons, Int.fareyRightSubinterval_snd] using hne)
      rw [List.nil_append, Int.sternBrocotInterval_true_cons, Int.fareyRightSubinterval_snd,
        ← hval] at hlt'
      refine ⟨rw_, hval, hsuf.trans (List.suffix_cons true w), hlt', fun aw haw ⟨hl1, hl2⟩ ↦ ?_⟩
      rcases isSuffix_cons_iff.mp haw with rfl | haw_w
      · exact lt_irrefl _ hl1
      · exact hcl aw haw_w ⟨(lt_sternBrocotVal_append_true [] w).trans hl1, hl2⟩

/-- When the left bracket endpoint
`(PaperLib.Int.sternBrocotInterval (sternBrocotEquiv.symm q)).1` is not `(0, 1)`, it defines a
positive rational ancestor of `q` strictly less than `q` with no ancestor of `q` strictly between
them. -/
theorem isAncestor_leftBracket_closest (q : {q : ℚ // 0 < q})
    (hne : (Int.sternBrocotInterval (sternBrocotEquiv.symm q)).1 ≠ (0, 1)) :
    let l : {x : ℚ // 0 < x} :=
      ⟨Int.pairToRat (Int.sternBrocotInterval (sternBrocotEquiv.symm q)).1,
        (Int.isPosRatBracket_sternBrocotInterval _).pairToRat_left_pos_of_ne hne⟩
    isTree_sternBrocotGraph.IsAncestor ⟨1, one_pos⟩ l q ∧ l < q ∧ ∀ a : {x : ℚ // 0 < x},
      isTree_sternBrocotGraph.IsAncestor ⟨1, one_pos⟩ a q → ¬ (l < a ∧ a < q) := by
  dsimp only; set w := sternBrocotEquiv.symm q
  obtain ⟨lw, hval, hsuf, hlt, hclosest⟩ := leftBracket_word_properties w hne
  have hl_eq : (⟨Int.pairToRat (Int.sternBrocotInterval w).1,
      (Int.isPosRatBracket_sternBrocotInterval w).pairToRat_left_pos_of_ne hne⟩ :
        {x : ℚ // 0 < x}) = sternBrocotVal lw := Subtype.ext hval.symm
  refine ⟨by rwa [isAncestor_sternBrocotGraph_iff_suffix, hl_eq,
      sternBrocotEquiv_symm_sternBrocotVal],
    by rwa [hl_eq, ← sternBrocotEquiv_symm_apply_eq q], fun a ha ⟨hla, haq⟩ ↦ ?_⟩
  rw [isAncestor_sternBrocotGraph_iff_suffix] at ha
  rw [hl_eq, ← sternBrocotEquiv_symm_apply_eq a] at hla
  rw [← sternBrocotEquiv_symm_apply_eq a, ← sternBrocotEquiv_symm_apply_eq q] at haq
  exact hclosest (sternBrocotEquiv.symm a) ha ⟨hla, haq⟩

/-- When the right bracket endpoint
`(PaperLib.Int.sternBrocotInterval (sternBrocotEquiv.symm q)).2` is not `(1, 0)`, it defines a
positive rational ancestor of `q` strictly greater than `q` with no ancestor of `q` strictly between
them. -/
theorem isAncestor_rightBracket_closest (q : {q : ℚ // 0 < q})
    (hne : (Int.sternBrocotInterval (sternBrocotEquiv.symm q)).2 ≠ (1, 0)) :
    let r : {x : ℚ // 0 < x} :=
      ⟨Int.pairToRat (Int.sternBrocotInterval (sternBrocotEquiv.symm q)).2,
        (Int.isPosRatBracket_sternBrocotInterval _).pairToRat_right_pos_of_ne hne⟩
    isTree_sternBrocotGraph.IsAncestor ⟨1, one_pos⟩ r q ∧ q < r ∧ ∀ a : {x : ℚ // 0 < x},
      isTree_sternBrocotGraph.IsAncestor ⟨1, one_pos⟩ a q → ¬ (q < a ∧ a < r) := by
  dsimp only; set w := sternBrocotEquiv.symm q
  obtain ⟨rw_, hval, hsuf, hlt, hclosest⟩ := rightBracket_word_properties w hne
  have hr_eq : (⟨Int.pairToRat (Int.sternBrocotInterval w).2,
      (Int.isPosRatBracket_sternBrocotInterval w).pairToRat_right_pos_of_ne hne⟩ :
        {x : ℚ // 0 < x}) = sternBrocotVal rw_ := Subtype.ext hval.symm
  refine ⟨by rwa [isAncestor_sternBrocotGraph_iff_suffix, hr_eq,
      sternBrocotEquiv_symm_sternBrocotVal],
    by rwa [hr_eq, ← sternBrocotEquiv_symm_apply_eq q], fun a ha ⟨hqa, har⟩ ↦ ?_⟩
  rw [isAncestor_sternBrocotGraph_iff_suffix] at ha
  rw [← sternBrocotEquiv_symm_apply_eq q, ← sternBrocotEquiv_symm_apply_eq a] at hqa
  rw [hr_eq, ← sternBrocotEquiv_symm_apply_eq a] at har
  exact hclosest (sternBrocotEquiv.symm a) ha ⟨hqa, har⟩

/-- Concrete positive graph witness: `1` and `1 / 2` are adjacent in
`PaperLib.Rat.sternBrocotGraph`. -/
theorem sternBrocotGraph_adj_one_one_half :
    sternBrocotGraph.Adj ⟨1, one_pos⟩ ⟨1 / 2, by norm_num⟩ := by
  rw [sternBrocotGraph_adj_iff,
    show sternBrocotEquiv.symm ⟨1, one_pos⟩ = [] by
      rw [← sternBrocotVal_nil, sternBrocotEquiv_symm_sternBrocotVal],
    show sternBrocotEquiv.symm ⟨1 / 2, by norm_num⟩ = [false] by
      rw [← sternBrocotVal_singleton_false, sternBrocotEquiv_symm_sternBrocotVal]]
  exact Or.inr ⟨false, rfl⟩

/-- Concrete negative graph witness: `1` and `1 / 3` are not adjacent in
`PaperLib.Rat.sternBrocotGraph`. -/
theorem not_sternBrocotGraph_adj_one_one_third :
    ¬ sternBrocotGraph.Adj ⟨1, one_pos⟩ ⟨1 / 3, by norm_num⟩ := by
  have h13 : sternBrocotVal [false, false] = ⟨1 / 3, by norm_num⟩ := by
    ext; simp [coe_sternBrocotVal, Int.pairToRat_def, Int.sternBrocotPair_def]
  rw [sternBrocotGraph_adj_iff,
    show sternBrocotEquiv.symm ⟨1, one_pos⟩ = [] by
      rw [← sternBrocotVal_nil, sternBrocotEquiv_symm_sternBrocotVal],
    show sternBrocotEquiv.symm ⟨1 / 3, by norm_num⟩ = [false, false] by
      rw [← h13, sternBrocotEquiv_symm_sternBrocotVal]]
  rintro (⟨b, hb⟩ | ⟨b, hb⟩) <;> simp at hb

end PaperLib.Rat
