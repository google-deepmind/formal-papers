module

public import PaperLib.AlgebraicGeometry.Enumerative.SchubertDegree

import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Pieri

/-!
# Two-Row Grassmannian Schubert Calculus and Oliveira's Alternating Catalan Formula

Characteristic-free Schubert calculus on Grassmannians of lines `Gr(2, m + 2)` over an arbitrary
commutative ring `R`. We introduce totalized two-row Young diagrams `twoRowDiagram a b` (row
lengths `a` and `min a b`) and their Schubert classes `twoRowClass R m a b ∈ S_{2, m}(R)`,
establish the two-row Giambelli formula and key algebraic relations among `σ_1, σ_2, σ_3, σ_4,
σ_{1, 1}, σ_{3, 1}`, prove the column-shift rule `σ_{a, b} * σ_{1, 1} = σ_{a + 1, b + 1}`, and
derive Oliveira's alternating Catalan intersection formula
`deg_{2, m}(σ_1^{2 k} σ_2^{m - k}) = ∑_{i = 0}^{m - k} (-1)^i \binom{m - k}{i} C_{m - i}`
together with codimension vanishing and self-dual fourth-power degree evaluations
`deg_{2, 2(a + b)}(σ_{a, b}^4) = a - b + 1`.

## Main declarations

- `YoungDiagram.twoRowDiagram`, `YoungDiagram.rowLen_twoRowDiagram`,
  `YoungDiagram.colLen_twoRowDiagram`, `YoungDiagram.card_twoRowDiagram`,
  `YoungDiagram.fitsInBox_twoRowDiagram_iff`, `YoungDiagram.twoRowDiagram_zero`,
  `YoungDiagram.twoRowDiagram_self`, `YoungDiagram.twoRowDiagram_boxTop`,
  `YoungDiagram.twoRowDiagram_dual`.
- `MvPolynomial.twoRowClass`, `MvPolynomial.twoRowClass_zero_right`,
  `MvPolynomial.twoRowClass_eq_zero_of_gt`, `MvPolynomial.twoRowClass_eq_giambelli`,
  `MvPolynomial.schubertDegree_twoRowClass`.
- `MvPolynomial.twoRowClass_mul_one_one`, `MvPolynomial.twoRowClass_mul_one_one_pow`,
  `MvPolynomial.twoRowClass_one_one_pow`, `MvPolynomial.twoRowClass_one_one`,
  `MvPolynomial.specialSchubertClass_two_eq`, `MvPolynomial.twoRowClass_three_one`,
  `MvPolynomial.specialSchubertClass_four_add_twoRowClass_three_one`,
  `MvPolynomial.specialSchubertClass_three_eq`,
  `MvPolynomial.specialSchubertClass_four_add_twoRowClass_three_one_eq`.
- `MvPolynomial.schubertDegree_specialOne_pow_mul_oneOne_pow`,
  `MvPolynomial.schubertDegree_specialOne_pow_mul_oneOne_pow_eq_zero`,
  `MvPolynomial.specialOne_pow_mul_specialTwo_pow_eq_sum`,
  `MvPolynomial.schubertDegree_specialOne_pow_mul_specialTwo_pow`,
  `MvPolynomial.schubertDegree_specialOne_pow_mul_specialTwo_pow_eq_zero`,
  `MvPolynomial.schubertDegree_specialOne_pow_mul_specialTwo_pow_two_mul`,
  `MvPolynomial.schubertDegree_specialOne_sq_mul_specialTwo_two`.
- `MvPolynomial.specialSchubertClass_sq_eq_sum`,
  `MvPolynomial.schubertDegree_twoRowClass_pow_four`,
  `MvPolynomial.schubertDegree_specialTwo_pow_four_four`,
  `MvPolynomial.schubertDegree_twoRowClass_three_one_pow_four`,
  `MvPolynomial.schubertDegree_specialFour_pow_four`,
  `MvPolynomial.schubertDegree_specialOne_sq_mul_specialTwo_ne_zero`,
  `MvPolynomial.schubertDegree_eight_pow_four_ne_zero`.
-/

public section

/-! ### Two-row Young diagrams -/

namespace YoungDiagram

/-- The two-row Young diagram with first row length `a` and second row length `min a b`
(totalized so that for `b ≤ a` its row lengths are `(a, b)`). -/
def twoRowDiagram (a b : ℕ) : YoungDiagram :=
  ofRowLens [a, min a b]
    (List.sortedGE_iff_pairwise.mpr
      (List.pairwise_cons.mpr ⟨by simp, List.pairwise_singleton _ _⟩))

/-- Unfolds `YoungDiagram.twoRowDiagram`. -/
theorem twoRowDiagram_def (a b : ℕ) :
    twoRowDiagram a b = ofRowLens [a, min a b]
      (List.sortedGE_iff_pairwise.mpr
        (List.pairwise_cons.mpr ⟨by simp, List.pairwise_singleton _ _⟩)) := (rfl)

/-- Membership characterization for `YoungDiagram.twoRowDiagram`. -/
@[simp, grind =] theorem mem_twoRowDiagram_iff {a b i j : ℕ} :
    (i, j) ∈ twoRowDiagram a b ↔ (i = 0 ∧ j < a) ∨ (i = 1 ∧ j < min a b) := by
  rw [twoRowDiagram_def, mem_ofRowLens]
  constructor
  · rintro ⟨hi, hj⟩
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact Or.inl ⟨rfl, by simpa using hj⟩
    · have hi1 : i = 1 := by simp only [List.length_cons, List.length_nil] at hi; omega
      subst hi1; exact Or.inr ⟨rfl, by simpa using hj⟩
  · rintro (⟨rfl, hj⟩ | ⟨rfl, hj⟩) <;> exact ⟨by simp, by simpa using hj⟩

/-- The `i`-th row length of `twoRowDiagram a b` is `a` at `i = 0`, `min a b` at `i = 1`, and `0`
for `i ≥ 2`. -/
@[simp, grind =] theorem rowLen_twoRowDiagram (a b i : ℕ) :
    (twoRowDiagram a b).rowLen i = if i = 0 then a else if i = 1 then min a b else 0 := by
  have hiff : ∀ j, j < (twoRowDiagram a b).rowLen i ↔
      j < (if i = 0 then a else if i = 1 then min a b else 0) := fun j ↦ by
    rw [← mem_iff_lt_rowLen, mem_twoRowDiagram_iff]; split_ifs <;> simp_all
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact lt_irrefl _ ((hiff _).mpr hlt)
  · exact lt_irrefl _ ((hiff _).mp hgt)

/-- The `j`-th column length of `twoRowDiagram a b` is `2` for `j < min a b`, `1` for
`min a b ≤ j < a`, and `0` for `a ≤ j`. -/
@[simp, grind =] theorem colLen_twoRowDiagram (a b j : ℕ) :
    (twoRowDiagram a b).colLen j = if j < min a b then 2 else if j < a then 1 else 0 := by
  have hiff : ∀ i, i < (twoRowDiagram a b).colLen j ↔
      i < (if j < min a b then 2 else if j < a then 1 else 0) := fun i ↦ by
    rw [← mem_iff_lt_colLen, mem_twoRowDiagram_iff]; split_ifs with hmin ha <;> omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact lt_irrefl _ ((hiff _).mpr hlt)
  · exact lt_irrefl _ ((hiff _).mp hgt)

/-- Every two-row Young diagram has at most `2` rows. -/
theorem colLen_zero_twoRowDiagram_le (a b : ℕ) : (twoRowDiagram a b).colLen 0 ≤ 2 := by
  rw [colLen_twoRowDiagram]; split_ifs <;> omega

/-- The cardinality of `twoRowDiagram a b` is `a + min a b`. -/
@[simp] theorem card_twoRowDiagram (a b : ℕ) : (twoRowDiagram a b).card = a + min a b := by
  rw [card_eq_sum_range_rowLen _ (colLen_zero_twoRowDiagram_le a b), Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, rowLen_twoRowDiagram, rowLen_twoRowDiagram]
  simp

/-- When `b ≤ a`, the cardinality of `twoRowDiagram a b` is `a + b`. -/
theorem card_twoRowDiagram_of_le {a b : ℕ} (hab : b ≤ a) :
    (twoRowDiagram a b).card = a + b := by
  rw [card_twoRowDiagram, min_eq_right hab]

/-- `twoRowDiagram a b` fits inside the `2 × m` rectangle if and only if `a ≤ m`. -/
theorem fitsInBox_twoRowDiagram_iff (m a b : ℕ) :
    (twoRowDiagram a b).FitsInBox 2 m ↔ a ≤ m := by
  rw [fitsInBox_iff, rowLen_twoRowDiagram, ite_eq_left rfl]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨colLen_zero_twoRowDiagram_le a b, h⟩⟩

/-- Whenever the first row length is `0`, `twoRowDiagram 0 b` is the empty diagram `⊥`. -/
@[simp] theorem twoRowDiagram_zero (b : ℕ) : twoRowDiagram 0 b = ⊥ :=
  rowLen_injective <| funext fun i ↦ by rw [rowLen_twoRowDiagram, rowLen_bot]; split_ifs <;> simp

/-- Every Young diagram with at most `2` rows is reconstructed as
`twoRowDiagram (μ.rowLen 0) (μ.rowLen 1)`. -/
theorem twoRowDiagram_self {μ : YoungDiagram} (hcol : μ.colLen 0 ≤ 2) :
    twoRowDiagram (μ.rowLen 0) (μ.rowLen 1) = μ :=
  rowLen_injective <| funext fun i ↦ by
    rw [rowLen_twoRowDiagram]
    rcases lt_or_ge i 2 with hi | hi
    · rcases Nat.eq_zero_or_pos i with rfl | hipos
      · simp
      · obtain rfl : i = 1 := by omega
        simp [min_eq_right (μ.rowLen_anti 0 1 (Nat.zero_le 1))]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega),
        rowLen_eq_zero_iff.mpr (hcol.trans hi)]

/-- The square two-row diagram `twoRowDiagram m m` equals the full `2 × m` rectangle
`boxTop 2 m`. -/
theorem twoRowDiagram_boxTop (m : ℕ) : twoRowDiagram m m = (BoxDiagram.boxTop 2 m).val :=
  rowLen_injective <| funext fun i ↦ by
    rw [rowLen_twoRowDiagram, BoxDiagram.rowLen_boxTop]; split_ifs <;> omega

/-- Replacing `b` by `min a b` leaves `twoRowDiagram a b` unchanged. -/
theorem twoRowDiagram_min_right (a b : ℕ) : twoRowDiagram a (min a b) = twoRowDiagram a b :=
  rowLen_injective <| funext fun i ↦ by
    rw [rowLen_twoRowDiagram, rowLen_twoRowDiagram, min_eq_right (min_le_left a b)]

/-- Complementary duality of a two-row diagram inside `BoxDiagram 2 m`: for `b ≤ a ≤ m`,
the dual of `(a, b)` in the `2 × m` rectangle is `(m - b, m - a)`. -/
theorem twoRowDiagram_dual (m : ℕ) {a b : ℕ} (hab : b ≤ a) (ha : a ≤ m) :
    (BoxDiagram.dual
      (⟨twoRowDiagram a b, (fitsInBox_twoRowDiagram_iff m a b).mpr ha⟩ : BoxDiagram 2 m)).val =
      twoRowDiagram (m - b) (m - a) :=
  rowLen_injective <| funext fun i ↦ by
    rw [rowLen_twoRowDiagram]
    rcases lt_or_ge i 2 with hi | hi
    · rw [BoxDiagram.rowLen_dual_of_lt _ hi, rowLen_twoRowDiagram]
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · simp [min_eq_right hab]
      · obtain rfl : i = 1 := by omega
        simp [min_eq_right (Nat.sub_le_sub_left hab m)]
    · rw [BoxDiagram.rowLen_dual_of_le _ hi, ite_eq_right (by omega), ite_eq_right (by omega)]

end YoungDiagram

/-! ### Two-row Schubert classes, Giambelli relations, and `σ_{1, 1}` column shift -/

namespace MvPolynomial

/-- The two-row Schubert class `σ_{a, b} ∈ S_{2, m}(R)` attached to
`YoungDiagram.twoRowDiagram a b` on the Grassmannian of lines `Gr(2, m + 2)`. -/
noncomputable def twoRowClass (R : Type*) [CommRing R] (m a b : ℕ) : SchubertRing R 2 m :=
  schubertClass R 2 m (YoungDiagram.twoRowDiagram a b)

/-- Unfolds `MvPolynomial.twoRowClass`. -/
theorem twoRowClass_def (R : Type*) [CommRing R] (m a b : ℕ) :
    twoRowClass R m a b = schubertClass R 2 m (YoungDiagram.twoRowDiagram a b) := (rfl)

/-- The empty two-row Schubert class `σ_{0, b}` equals `1`. -/
@[simp] theorem twoRowClass_zero_left (R : Type*) [CommRing R] (m b : ℕ) :
    twoRowClass R m 0 b = 1 := by
  rw [twoRowClass_def, YoungDiagram.twoRowDiagram_zero, schubertClass_bot]

/-- Whenever `m < a`, the two-row Schubert class `σ_{a, b}` vanishes in `SchubertRing R 2 m`. -/
theorem twoRowClass_eq_zero_of_gt {R : Type*} [CommRing R] {m a b : ℕ} (hma : m < a) :
    twoRowClass R m a b = 0 :=
  schubertClass_eq_zero_of_not_fitsInBox fun h ↦
    hma.not_ge ((YoungDiagram.fitsInBox_twoRowDiagram_iff m a b).mp h)

/-- **Two-row Giambelli formula** in `SchubertRing R 2 m`: for all `m : ℕ` and `b ≤ a`,
`σ_{a, b} = σ_a * σ_b - σ_{a + 1} * σ_{b - 1}`. -/
theorem twoRowClass_eq_giambelli (R : Type*) [CommRing R] (m : ℕ) {a b : ℕ} (hab : b ≤ a) :
    twoRowClass R m a b =
      specialSchubertClass R 2 m (a : ℤ) * specialSchubertClass R 2 m (b : ℤ) -
        specialSchubertClass R 2 m ((a : ℤ) + 1) *
          specialSchubertClass R 2 m ((b : ℤ) - 1) := by
  by_cases ha : a ≤ m
  · let lam : YoungDiagram.BoxDiagram 2 m :=
      ⟨YoungDiagram.twoRowDiagram a b, (YoungDiagram.fitsInBox_twoRowDiagram_iff m a b).mpr ha⟩
    change schubertClass R 2 m lam.val = _
    rw [schubertClass_eq_det_specialSchubertClass R lam, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, lam,
      YoungDiagram.rowLen_twoRowDiagram, ite_true, one_ne_zero, ite_false, min_eq_right hab,
      sub_zero, add_zero, sub_add_cancel]
  · have hma : m < a := not_le.mp ha
    rw [twoRowClass_eq_zero_of_gt hma,
      specialSchubertClass_of_gt (by omega : (m : ℤ) < (a : ℤ)),
      specialSchubertClass_of_gt (by omega : (m : ℤ) < (a : ℤ) + 1),
      zero_mul, zero_mul, sub_zero]

/-- A single-row Schubert class `σ_{a, 0}` equals the special Schubert class `σ_a`. -/
@[simp] theorem twoRowClass_zero_right (R : Type*) [CommRing R] (m a : ℕ) :
    twoRowClass R m a 0 = specialSchubertClass R 2 m (a : ℤ) := by
  rw [twoRowClass_eq_giambelli R m (Nat.zero_le a)]; simp

/-- Top-degree evaluation of `twoRowClass R m a b`: equals `1` if `a = m ∧ m ≤ b` and `0`
otherwise. -/
theorem schubertDegree_twoRowClass (R : Type*) [CommRing R] (m a b : ℕ) :
    schubertDegree R 2 m (twoRowClass R m a b) = if a = m ∧ m ≤ b then 1 else 0 := by
  by_cases ha : a ≤ m
  · let lam : YoungDiagram.BoxDiagram 2 m :=
      ⟨YoungDiagram.twoRowDiagram a b, (YoungDiagram.fitsInBox_twoRowDiagram_iff m a b).mpr ha⟩
    change schubertDegree R 2 m (schubertClass R 2 m lam.val) = _
    rw [schubertDegree_schubertClass_boxDiagram]
    have hiff : lam = YoungDiagram.BoxDiagram.boxTop 2 m ↔ a = m ∧ m ≤ b := by
      constructor
      · intro h
        have h0 := congrArg (fun x : YoungDiagram.BoxDiagram 2 m ↦ x.val.rowLen 0) h
        have h1 := congrArg (fun x : YoungDiagram.BoxDiagram 2 m ↦ x.val.rowLen 1) h
        simp only [lam, YoungDiagram.rowLen_twoRowDiagram, YoungDiagram.BoxDiagram.rowLen_boxTop,
          ite_true, one_ne_zero, ite_false, show (0 : ℕ) < 2 by omega,
          show (1 : ℕ) < 2 by omega] at h0 h1
        omega
      · rintro ⟨rfl, hmb⟩
        refine Subtype.ext ?_
        change YoungDiagram.twoRowDiagram a b = (YoungDiagram.BoxDiagram.boxTop 2 a).val
        rw [← YoungDiagram.twoRowDiagram_boxTop, ← YoungDiagram.twoRowDiagram_min_right a b,
          min_eq_left hmb]
    simp [hiff]
  · have hma : m < a := not_le.mp ha
    rw [twoRowClass_eq_zero_of_gt hma, map_zero, ite_eq_right (by omega)]

/-- The full rectangular two-row class `σ_{m, m}` has Schubert degree `1`. -/
@[simp] theorem schubertDegree_twoRowClass_self (R : Type*) [CommRing R] (m : ℕ) :
    schubertDegree R 2 m (twoRowClass R m m m) = 1 := by
  rw [schubertDegree_twoRowClass, ite_eq_left ⟨rfl, le_rfl⟩]

private theorem esymm_two_mul_diagramSchurPoly (R : Type*) [CommRing R] {μ : YoungDiagram}
    (hcol : μ.colLen 0 ≤ 2) :
    esymm (Fin 2) R 2 * TauCeti.diagramSchurPoly 2 R μ =
      TauCeti.diagramSchurPoly 2 R
        (YoungDiagram.twoRowDiagram (μ.rowLen 0 + 1) (μ.rowLen 1 + 1)) := by
  classical
  rw [TauCeti.esymm_mul_diagramSchurPoly]
  set μ' := YoungDiagram.twoRowDiagram (μ.rowLen 0 + 1) (μ.rowLen 1 + 1)
  have hanti : μ.rowLen 1 ≤ μ.rowLen 0 := μ.rowLen_anti 0 1 (Nat.zero_le 1)
  have hcard : μ'.card = μ.card + 2 := by
    rw [YoungDiagram.card_twoRowDiagram_of_le (Nat.add_le_add_right hanti 1),
      YoungDiagram.card_eq_sum_range_rowLen μ hcol, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero]; omega
  let p₀ : (μ.card + 2).Partition := μ'.toPartition hcard
  have hp₀_strip : (YoungDiagram.ofPartition p₀).IsVerticalStrip μ := by
    rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.isVerticalStrip_iff]; intro i
    rcases lt_or_ge i 2 with hi | hi
    · rcases Nat.eq_zero_or_pos i with rfl | hipos
      · simp only [μ', YoungDiagram.rowLen_twoRowDiagram, ite_true]; omega
      · obtain rfl : i = 1 := by omega
        simp only [μ', YoungDiagram.rowLen_twoRowDiagram, one_ne_zero, ite_false, ite_true,
          min_eq_right (Nat.add_le_add_right hanti 1)]; omega
    · rw [YoungDiagram.rowLen_twoRowDiagram, ite_eq_right (by omega), ite_eq_right (by omega),
        YoungDiagram.rowLen_eq_zero_iff.mpr (hcol.trans hi)]; omega
  rw [Finset.filter_congr_decidable,
    ← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hp₀_strip⟩)]
  have hrest : ∑ p ∈ (Finset.univ.filter (fun p : (μ.card + 2).Partition ↦
      (YoungDiagram.ofPartition p).IsVerticalStrip μ)).erase p₀,
      TauCeti.diagramSchurPoly 2 R (YoungDiagram.ofPartition p) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    obtain ⟨hp_ne, hp_mem⟩ := Finset.mem_erase.mp hp
    have hstrip := YoungDiagram.isVerticalStrip_iff.mp (Finset.mem_filter.mp hp_mem).2
    by_cases hpcol : (YoungDiagram.ofPartition p).colLen 0 ≤ 2
    · exfalso; apply hp_ne; apply YoungDiagram.ofPartition_injective
      rw [YoungDiagram.ofPartition_toPartition]
      have hsum_p := YoungDiagram.card_eq_sum_range_rowLen (YoungDiagram.ofPartition p) hpcol
      have hsum_μ := YoungDiagram.card_eq_sum_range_rowLen μ hcol
      rw [YoungDiagram.card_ofPartition, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero] at hsum_p
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hsum_μ
      have h0 := hstrip 0; have h1 := hstrip 1
      rw [← YoungDiagram.twoRowDiagram_self hpcol]
      exact congrArg₂ YoungDiagram.twoRowDiagram (by omega) (by omega)
    · exact TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen (not_le.mp hpcol)
  rw [hrest, add_zero, YoungDiagram.ofPartition_toPartition]

private theorem schurSym_twoRow_mul_one_one (R : Type*) [CommRing R] (a b : ℕ) :
    schurSym R 2 (YoungDiagram.twoRowDiagram a b) * schurSym R 2 (YoungDiagram.twoRowDiagram 1 1) =
      schurSym R 2 (YoungDiagram.twoRowDiagram (a + 1) (b + 1)) := by
  have he2 : TauCeti.diagramSchurPoly 2 R (YoungDiagram.twoRowDiagram 1 1) = esymm (Fin 2) R 2 := by
    have h := esymm_two_mul_diagramSchurPoly R (μ := ⊥) (by simp)
    simpa [YoungDiagram.rowLen_bot] using h.symm
  apply Subtype.ext
  rw [Subalgebra.coe_mul, coe_schurSym, coe_schurSym, coe_schurSym, he2, mul_comm,
    esymm_two_mul_diagramSchurPoly R (YoungDiagram.colLen_zero_twoRowDiagram_le a b)]
  congr 1
  simp only [YoungDiagram.rowLen_twoRowDiagram, ite_true, one_ne_zero, ite_false]
  rw [← min_add_add_right, YoungDiagram.twoRowDiagram_min_right]

/-- **Column-shift multiplication by `σ_{1, 1}`** on `Gr(2, m + 2)`: for all `m, a, b : ℕ`,
`σ_{a, b} * σ_{1, 1} = σ_{a + 1, b + 1}`. -/
theorem twoRowClass_mul_one_one (R : Type*) [CommRing R] (m a b : ℕ) :
    twoRowClass R m a b * twoRowClass R m 1 1 = twoRowClass R m (a + 1) (b + 1) := by
  rw [twoRowClass_def, twoRowClass_def, twoRowClass_def, schubertClass_def, schubertClass_def,
    schubertClass_def, ← map_mul, schurSym_twoRow_mul_one_one]

/-- Iterated column-shift multiplication by `σ_{1, 1}^r`:
`σ_{a, b} * σ_{1, 1}^r = σ_{a + r, b + r}`. -/
theorem twoRowClass_mul_one_one_pow (R : Type*) [CommRing R] (m a b r : ℕ) :
    twoRowClass R m a b * twoRowClass R m 1 1 ^ r = twoRowClass R m (a + r) (b + r) := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, ← mul_assoc, ih, twoRowClass_mul_one_one]; simp [Nat.add_assoc]

/-- Powers of `σ_{1, 1}` yield the square rectangular classes: `σ_{1, 1}^r = σ_{r, r}`. -/
theorem twoRowClass_one_one_pow (R : Type*) [CommRing R] (m r : ℕ) :
    twoRowClass R m 1 1 ^ r = twoRowClass R m r r := by
  simpa using twoRowClass_mul_one_one_pow R m 0 0 r

/-- Giambelli relation `σ_{1, 1} = σ_1^2 - σ_2` on `Gr(2, m + 2)`. -/
theorem twoRowClass_one_one (R : Type*) [CommRing R] (m : ℕ) :
    twoRowClass R m 1 1 = specialSchubertClass R 2 m 1 ^ 2 - specialSchubertClass R 2 m 2 := by
  have h := twoRowClass_eq_giambelli R m (le_refl 1); norm_num at h; rw [h, sq]

/-- Expressing `σ_2` in terms of `σ_1` and `σ_{1, 1}`: `σ_2 = σ_1^2 - σ_{1, 1}`. -/
theorem specialSchubertClass_two_eq (R : Type*) [CommRing R] (m : ℕ) :
    specialSchubertClass R 2 m 2 = specialSchubertClass R 2 m 1 ^ 2 - twoRowClass R m 1 1 := by
  rw [twoRowClass_one_one]; ring

/-- Giambelli relation `σ_{3, 1} = σ_1 * σ_3 - σ_4` on `Gr(2, m + 2)`. -/
theorem twoRowClass_three_one (R : Type*) [CommRing R] (m : ℕ) :
    twoRowClass R m 3 1 =
      specialSchubertClass R 2 m 1 * specialSchubertClass R 2 m 3 -
        specialSchubertClass R 2 m 4 := by
  have h := twoRowClass_eq_giambelli R m (by omega : 1 ≤ 3); norm_num at h; rw [h, mul_comm]

/-- Sum relation `σ_4 + σ_{3, 1} = σ_1 * σ_3` on `Gr(2, m + 2)`. -/
theorem specialSchubertClass_four_add_twoRowClass_three_one (R : Type*) [CommRing R] (m : ℕ) :
    specialSchubertClass R 2 m 4 + twoRowClass R m 3 1 =
      specialSchubertClass R 2 m 1 * specialSchubertClass R 2 m 3 := by
  rw [twoRowClass_three_one]; ring

/-- Expressing `σ_3` purely in terms of `σ_1` and `σ_2`:
`σ_3 = σ_1 * (2 * σ_2 - σ_1^2)` in `SchubertRing R 2 m`. -/
theorem specialSchubertClass_three_eq (R : Type*) [CommRing R] (m : ℕ) :
    specialSchubertClass R 2 m 3 =
      specialSchubertClass R 2 m 1 *
        (2 * specialSchubertClass R 2 m 2 - specialSchubertClass R 2 m 1 ^ 2) := by
  have hg := twoRowClass_eq_giambelli R m (by omega : 1 ≤ 2); norm_num at hg
  have hshift : twoRowClass R m 2 1 = specialSchubertClass R 2 m 1 * twoRowClass R m 1 1 := by
    simpa using (twoRowClass_mul_one_one R m 1 0).symm
  rw [twoRowClass_one_one] at hshift
  linear_combination -(hg.symm.trans hshift)

/-- Polynomial expression for `σ_4 + σ_{3, 1}` in `σ_1` and `σ_2`:
`σ_4 + σ_{3, 1} = σ_1^2 * (2 * σ_2 - σ_1^2)` in `SchubertRing R 2 m`. -/
theorem specialSchubertClass_four_add_twoRowClass_three_one_eq (R : Type*) [CommRing R] (m : ℕ) :
    specialSchubertClass R 2 m 4 + twoRowClass R m 3 1 =
      specialSchubertClass R 2 m 1 ^ 2 *
        (2 * specialSchubertClass R 2 m 2 - specialSchubertClass R 2 m 1 ^ 2) := by
  rw [specialSchubertClass_four_add_twoRowClass_three_one, specialSchubertClass_three_eq]; ring

/-! ### Oliveira's alternating Catalan intersection formula and codimension vanishing -/

/-- **Catalan evaluation for `σ_1^{2(m - r)} * σ_{1, 1}^r`**: for `r ≤ m`,
`deg_{2, m}(σ_1^{2(m - r)} * σ_{1, 1}^r) = C_{m - r}`. -/
theorem schubertDegree_specialOne_pow_mul_oneOne_pow (R : Type*) [CommRing R] {m r : ℕ}
    (hr : r ≤ m) :
    schubertDegree R 2 m
        (specialSchubertClass R 2 m 1 ^ (2 * (m - r)) * twoRowClass R m 1 1 ^ r) =
      (catalan (m - r) : R) := by
  classical
  rw [specialSchubertClass_one_pow, Finset.sum_mul, map_sum]
  let ν₀ : YoungDiagram.BoxDiagram 2 m :=
    ⟨YoungDiagram.twoRowDiagram (m - r) (m - r),
      (YoungDiagram.fitsInBox_twoRowDiagram_iff m (m - r) (m - r)).mpr (Nat.sub_le m r)⟩
  have hmem : ν₀ ∈ Finset.univ.filter
      (fun ν : YoungDiagram.BoxDiagram 2 m ↦ ν.val.card = 2 * (m - r)) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only [ν₀]
    rw [YoungDiagram.card_twoRowDiagram_of_le le_rfl]; omega
  rw [Finset.sum_eq_single ν₀]
  · rw [smul_mul_assoc, map_smul]
    change (TauCeti.standardCount (YoungDiagram.twoRowDiagram (m - r) (m - r)) : R) •
      schubertDegree R 2 m (twoRowClass R m (m - r) (m - r) * twoRowClass R m 1 1 ^ r) = _
    rw [twoRowClass_mul_one_one_pow, Nat.sub_add_cancel hr, schubertDegree_twoRowClass_self,
      smul_eq_mul, mul_one, YoungDiagram.twoRowDiagram_boxTop,
      TauCeti.standardCount_boxTop_two_eq_catalan]
  · intro ν hν hne
    rw [smul_mul_assoc, map_smul]
    have hνeq : schubertClass R 2 m ν.val = twoRowClass R m (ν.val.rowLen 0) (ν.val.rowLen 1) := by
      rw [twoRowClass_def, YoungDiagram.twoRowDiagram_self ν.colLen_zero_le]
    rw [hνeq, twoRowClass_mul_one_one_pow, schubertDegree_twoRowClass, ite_eq_right, smul_zero]
    rintro ⟨h0, h1⟩
    apply hne
    have hanti := ν.val.rowLen_anti 0 1 (Nat.zero_le 1)
    refine Subtype.ext ?_
    dsimp only [ν₀]
    rw [← YoungDiagram.twoRowDiagram_self ν.colLen_zero_le]
    exact congrArg₂ YoungDiagram.twoRowDiagram (by omega) (by omega)
  · intro hnot; exact False.elim (hnot hmem)

/-- Codimension vanishing for monomials `σ_1^d * σ_{1, 1}^r`: whenever `d + 2 * r ≠ 2 * m`,
`deg_{2, m}(σ_1^d * σ_{1, 1}^r) = 0`. -/
theorem schubertDegree_specialOne_pow_mul_oneOne_pow_eq_zero {R : Type*} [CommRing R] {m d r : ℕ}
    (hne : d + 2 * r ≠ 2 * m) :
    schubertDegree R 2 m (specialSchubertClass R 2 m 1 ^ d * twoRowClass R m 1 1 ^ r) = 0 := by
  classical
  rw [specialSchubertClass_one_pow, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun ν hν ↦ ?_
  have hcard : ν.val.card = d := (Finset.mem_filter.mp hν).2
  have hsum := YoungDiagram.card_eq_sum_range_rowLen ν.val ν.colLen_zero_le
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum
  have hanti := ν.val.rowLen_anti 0 1 (Nat.zero_le 1)
  rw [smul_mul_assoc, map_smul]
  have hνeq : schubertClass R 2 m ν.val = twoRowClass R m (ν.val.rowLen 0) (ν.val.rowLen 1) := by
    rw [twoRowClass_def, YoungDiagram.twoRowDiagram_self ν.colLen_zero_le]
  rw [hνeq, twoRowClass_mul_one_one_pow, schubertDegree_twoRowClass,
    ite_eq_right (by omega), smul_zero]

/-- Binomial expansion of `σ_1^a * σ_2^b` in `SchubertRing R 2 m` into
`σ_1^{a + 2(b - i)} σ_{1, 1}^i` via `σ_2 = σ_1^2 - σ_{1, 1}`. -/
theorem specialOne_pow_mul_specialTwo_pow_eq_sum (R : Type*) [CommRing R] (m a b : ℕ) :
    specialSchubertClass R 2 m 1 ^ a * specialSchubertClass R 2 m 2 ^ b =
      ∑ i ∈ Finset.range (b + 1),
        ((-1 : R) ^ i * (b.choose i : R)) •
          (specialSchubertClass R 2 m 1 ^ (a + 2 * (b - i)) * twoRowClass R m 1 1 ^ i) := by
  rw [specialSchubertClass_two_eq, sub_eq_neg_add, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [neg_pow, ← pow_mul, Algebra.smul_def, map_mul, map_pow, map_neg, map_one, map_natCast,
    pow_add]
  ring

/-- **Oliveira's alternating Catalan intersection theorem**: over any commutative ring `R` and for
every `k ≤ m`, the top-degree intersection number of `σ_1^{2 k} * σ_2^{m - k}` on `Gr(2, m + 2)`
equals `∑_{i = 0}^{m - k} (-1)^i * (m - k).choose i * C_{m - i}`. -/
theorem schubertDegree_specialOne_pow_mul_specialTwo_pow (R : Type*) [CommRing R] {m k : ℕ}
    (hk : k ≤ m) :
    schubertDegree R 2 m
        (specialSchubertClass R 2 m 1 ^ (2 * k) * specialSchubertClass R 2 m 2 ^ (m - k)) =
      ∑ i ∈ Finset.range (m - k + 1),
        (-1 : R) ^ i * ((m - k).choose i : R) * (catalan (m - i) : R) := by
  rw [specialOne_pow_mul_specialTwo_pow_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have himk : i ≤ m - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [map_smul, show 2 * k + 2 * (m - k - i) = 2 * (m - i) by omega,
    schubertDegree_specialOne_pow_mul_oneOne_pow R (by omega : i ≤ m), smul_eq_mul]

/-- Codimension vanishing for `σ_1^a * σ_2^b` on `Gr(2, m + 2)`: whenever `a + 2 * b ≠ 2 * m`,
`deg_{2, m}(σ_1^a * σ_2^b) = 0`. -/
theorem schubertDegree_specialOne_pow_mul_specialTwo_pow_eq_zero {R : Type*} [CommRing R]
    {m a b : ℕ} (hne : a + 2 * b ≠ 2 * m) :
    schubertDegree R 2 m (specialSchubertClass R 2 m 1 ^ a * specialSchubertClass R 2 m 2 ^ b) =
      0 := by
  rw [specialOne_pow_mul_specialTwo_pow_eq_sum, map_sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hib : i ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [map_smul, schubertDegree_specialOne_pow_mul_oneOne_pow_eq_zero (by omega), smul_zero]

/-- Even-codimension specialization (`m = 2 * g`) of Oliveira's alternating Catalan theorem on
`Gr(2, 2 g + 2)`: for every `k ≤ 2 * g`, `deg_{2, 2 g}(σ_1^{2 k} σ_2^{2 g - k})` equals
`∑_{i = 0}^{2 g - k} (-1)^i * (2 g - k).choose i * C_{2 g - i}`. -/
theorem schubertDegree_specialOne_pow_mul_specialTwo_pow_two_mul (R : Type*) [CommRing R]
    {g k : ℕ} (hk : k ≤ 2 * g) :
    schubertDegree R 2 (2 * g)
        (specialSchubertClass R 2 (2 * g) 1 ^ (2 * k) *
          specialSchubertClass R 2 (2 * g) 2 ^ (2 * g - k)) =
      ∑ i ∈ Finset.range (2 * g - k + 1),
        (-1 : R) ^ i * ((2 * g - k).choose i : R) * (catalan (2 * g - i) : R) :=
  schubertDegree_specialOne_pow_mul_specialTwo_pow R hk

/-! ### Self-dual fourth-power Schubert degrees and concrete evaluations -/

/-- Pieri expansion of the square of a special Schubert class `σ_d^2` on `Gr(2, m + 2)` when
`2 * d ≤ m`: `σ_d^2 = ∑_{j = 0}^d σ_{d + j, d - j}`. -/
theorem specialSchubertClass_sq_eq_sum (R : Type*) [CommRing R] {m d : ℕ} (hd : 2 * d ≤ m) :
    specialSchubertClass R 2 m (d : ℤ) ^ 2 =
      ∑ j ∈ Finset.range (d + 1), twoRowClass R m (d + j) (d - j) := by
  classical
  have hdm : d ≤ m := by omega
  let lam : YoungDiagram.BoxDiagram 2 m :=
    ⟨YoungDiagram.twoRowDiagram d 0, (YoungDiagram.fitsInBox_twoRowDiagram_iff m d 0).mpr hdm⟩
  rw [sq]
  nth_rw 2 [← twoRowClass_zero_right R m d]
  rw [twoRowClass_def]
  change specialSchubertClass R 2 m (d : ℤ) * schubertClass R 2 m lam.val = _
  rw [specialSchubertClass_mul_schubertClass R d lam]
  symm
  refine Finset.sum_bij
    (fun j hj ↦ (⟨YoungDiagram.twoRowDiagram (d + j) (d - j),
      (YoungDiagram.fitsInBox_twoRowDiagram_iff m (d + j) (d - j)).mpr
        (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega)⟩ :
      YoungDiagram.BoxDiagram 2 m))
    (fun j hj ↦ ?_) (fun j₁ _ j₂ _ heq ↦ ?_) (fun ν hν ↦ ?_) (fun _ _ ↦ rfl)
  · have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · dsimp only [lam]
      rw [YoungDiagram.card_twoRowDiagram_of_le (by omega),
        YoungDiagram.card_twoRowDiagram_of_le (Nat.zero_le d)]
      omega
    · rw [YoungDiagram.interlacedBy_iff]
      intro i
      dsimp only [lam]
      simp only [YoungDiagram.rowLen_twoRowDiagram]
      rcases lt_or_ge i 2 with hi | hi
      · rcases Nat.eq_zero_or_pos i with rfl | hipos
        · simp [min_eq_right (by omega : d - j ≤ d + j)]
        · obtain rfl : i = 1 := by omega
          simp [min_eq_right (by omega : d - j ≤ d + j)]
      · simp only [ite_eq_right (by omega : i ≠ 0), ite_eq_right (by omega : i ≠ 1),
          ite_eq_right (by omega : i + 1 ≠ 0), ite_eq_right (by omega : i + 1 ≠ 1)]
        exact ⟨le_rfl, le_rfl⟩
  · have h0 := congrArg (fun x : YoungDiagram.BoxDiagram 2 m ↦ x.val.rowLen 0) heq
    simp only [YoungDiagram.rowLen_twoRowDiagram, ite_true] at h0
    omega
  · obtain ⟨-, hcard, hint⟩ := Finset.mem_filter.mp hν
    dsimp only [lam] at hcard hint
    rw [YoungDiagram.card_twoRowDiagram_of_le (Nat.zero_le d), add_zero] at hcard
    have hsum := YoungDiagram.card_eq_sum_range_rowLen ν.val ν.colLen_zero_le
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum
    have hint0 := (YoungDiagram.interlacedBy_iff.mp hint) 0
    simp only [YoungDiagram.rowLen_twoRowDiagram, ite_true] at hint0
    refine ⟨ν.val.rowLen 0 - d, Finset.mem_range.mpr (by omega), Subtype.ext ?_⟩
    dsimp only
    conv_rhs => rw [← YoungDiagram.twoRowDiagram_self ν.colLen_zero_le]
    exact congrArg₂ YoungDiagram.twoRowDiagram (by omega) (by omega)

/-- **Self-dual fourth-power degree formula**: for all `b ≤ a` and every commutative ring `R`,
the top-degree intersection number of `σ_{a, b}^4` on `Gr(2, 2(a + b) + 2)` equals `a - b + 1`. -/
theorem schubertDegree_twoRowClass_pow_four (R : Type*) [CommRing R] {a b : ℕ} (hab : b ≤ a) :
    schubertDegree R 2 (2 * (a + b)) (twoRowClass R (2 * (a + b)) a b ^ 4) =
      ((a - b + 1 : ℕ) : R) := by
  classical
  set m := 2 * (a + b)
  set d := a - b
  have hdecomp : twoRowClass R m a b =
      specialSchubertClass R 2 m (d : ℤ) * twoRowClass R m 1 1 ^ b := by
    rw [← twoRowClass_zero_right R m d, twoRowClass_mul_one_one_pow, Nat.sub_add_cancel hab,
      zero_add]
  have hsq : twoRowClass R m a b ^ 2 =
      ∑ j ∈ Finset.range (d + 1), twoRowClass R m (a + b + j) (a + b - j) := by
    rw [hdecomp, mul_pow, ← pow_mul, specialSchubertClass_sq_eq_sum R (by omega : 2 * d ≤ m),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [twoRowClass_mul_one_one_pow]
    exact congrArg₂ (twoRowClass R m) (by omega) (by omega)
  let box (j : ℕ) (hj : j ≤ d) : YoungDiagram.BoxDiagram 2 m :=
    ⟨YoungDiagram.twoRowDiagram (a + b + j) (a + b - j),
      (YoungDiagram.fitsInBox_twoRowDiagram_iff m (a + b + j) (a + b - j)).mpr (by omega)⟩
  have hdual : ∀ (j : ℕ) (hj : j ≤ d), (box j hj).dual = box j hj := fun j hj ↦ by
    refine Subtype.ext ?_
    dsimp only [box]
    rw [YoungDiagram.twoRowDiagram_dual m (by omega) (by omega)]
    exact congrArg₂ YoungDiagram.twoRowDiagram (by omega) (by omega)
  rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, hsq, Finset.sum_mul, map_sum]
  calc
    ∑ j ∈ Finset.range (d + 1),
        schubertDegree R 2 m
          (twoRowClass R m (a + b + j) (a + b - j) *
            ∑ l ∈ Finset.range (d + 1), twoRowClass R m (a + b + l) (a + b - l))
      = ∑ j ∈ Finset.range (d + 1), (1 : R) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [Finset.mul_sum, map_sum, Finset.sum_eq_single j]
        · change schubertDegree R 2 m
            (schubertClass R 2 m (box j hjd).val * schubertClass R 2 m (box j hjd).val) = 1
          conv_lhs => arg 2; arg 2; rw [← hdual j hjd]
          rw [schubertDegree_mul_dual, ite_eq_left rfl]
        · intro l hl hlj
          have hld : l ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          change schubertDegree R 2 m
            (schubertClass R 2 m (box j hjd).val * schubertClass R 2 m (box l hld).val) = 0
          conv_lhs => arg 2; arg 2; rw [← hdual l hld]
          rw [schubertDegree_mul_dual, ite_eq_right]
          intro heq
          have h0 := congrArg (fun x : YoungDiagram.BoxDiagram 2 m ↦ x.val.rowLen 0) heq
          simp only [box, YoungDiagram.rowLen_twoRowDiagram, ite_true] at h0
          exact hlj (by omega)
        · intro hnot; exact False.elim (hnot hj)
    _ = ((d + 1 : ℕ) : R) := by simp

/-- On `Gr(2, 6)` (`m = 4`), `deg_{2, 4}(σ_2^4) = 3`. -/
theorem schubertDegree_specialTwo_pow_four_four (R : Type*) [CommRing R] :
    schubertDegree R 2 4 (specialSchubertClass R 2 4 2 ^ 4) = 3 := by
  simpa using schubertDegree_twoRowClass_pow_four R (Nat.zero_le 2)

/-- On `Gr(2, 10)` (`m = 8`), `deg_{2, 8}(σ_{3, 1}^4) = 3`. -/
theorem schubertDegree_twoRowClass_three_one_pow_four (R : Type*) [CommRing R] :
    schubertDegree R 2 8 (twoRowClass R 8 3 1 ^ 4) = 3 := by
  simpa using schubertDegree_twoRowClass_pow_four R (by omega : 1 ≤ 3)

/-- On `Gr(2, 10)` (`m = 8`), `deg_{2, 8}(σ_4^4) = 5`. -/
theorem schubertDegree_specialFour_pow_four (R : Type*) [CommRing R] :
    schubertDegree R 2 8 (specialSchubertClass R 2 8 4 ^ 4) = 5 := by
  simpa using schubertDegree_twoRowClass_pow_four R (Nat.zero_le 4)

/-- On `Gr(2, 4)` (`m = 2`), `deg_{2, 2}(σ_1^2 * σ_2) = C_2 - C_1 = 1`. -/
theorem schubertDegree_specialOne_sq_mul_specialTwo_two (R : Type*) [CommRing R] :
    schubertDegree R 2 2 (specialSchubertClass R 2 2 1 ^ 2 * specialSchubertClass R 2 2 2) = 1 := by
  have h := schubertDegree_specialOne_pow_mul_specialTwo_pow R (m := 2) (k := 1) (by omega)
  norm_num [Finset.sum_range_succ, catalan_two, catalan_one] at h
  exact h

/-! ### Non-vacuity and sharpness witnesses -/

/-- Over any nontrivial commutative ring `R`, `deg_{2, 2}(σ_1^2 * σ_2) = 1 ≠ 0` while the
off-codimension intersection `deg_{2, 2}(σ_1 * σ_2)` vanishes. -/
theorem schubertDegree_specialOne_sq_mul_specialTwo_ne_zero (R : Type*) [CommRing R]
    [Nontrivial R] :
    schubertDegree R 2 2 (specialSchubertClass R 2 2 1 ^ 2 * specialSchubertClass R 2 2 2) ≠ 0 ∧
      schubertDegree R 2 2 (specialSchubertClass R 2 2 1 * specialSchubertClass R 2 2 2) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [schubertDegree_specialOne_sq_mul_specialTwo_two]
    exact one_ne_zero
  · simpa using schubertDegree_specialOne_pow_mul_specialTwo_pow_eq_zero (R := R)
      (m := 2) (a := 1) (b := 1) (by omega)

/-- Over any characteristic-zero commutative ring `R`, both fourth-power intersection numbers
`deg_{2, 8}(σ_{3, 1}^4) = 3` and `deg_{2, 8}(σ_4^4) = 5` on `Gr(2, 10)` are nonzero. -/
theorem schubertDegree_eight_pow_four_ne_zero (R : Type*) [CommRing R] [CharZero R] :
    schubertDegree R 2 8 (twoRowClass R 8 3 1 ^ 4) ≠ 0 ∧
      schubertDegree R 2 8 (specialSchubertClass R 2 8 4 ^ 4) ≠ 0 := by
  rw [schubertDegree_twoRowClass_three_one_pow_four, schubertDegree_specialFour_pow_four]
  norm_num

end MvPolynomial
