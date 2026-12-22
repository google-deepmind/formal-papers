module

public import PaperLib.Combinatorics.LatticePolytope.ShiftedPolytope
public import PaperLib.RepresentationTheory.SymmetricGroup.Plethysm.Basic
public import PaperLib.RepresentationTheory.SymmetricGroup.Plethysm.RectangularKronecker

import TauCeti.RepresentationTheory.ClassicalGroups.Unitary.Trick

/-!
# Two-Row Plethysm, Hermite Reciprocity, and Closed Cubic Formulas

Two-row theory of symmetric-power plethysm $h_d[h_k]$ and
$\mathrm{Sym}^d(\mathrm{Sym}^k(\mathbb{C}^2))$: explicit box-diagram bijection and two-variable
monomial expansion, Cayley--Sylvester formula, Hermite reciprocity (1854) at representation and
multiplicity levels, Vallejo--Macdonald equality with rectangular Kronecker coefficients,
universal polynomial and power-series $q$-binomial identities, closed formulas for $d = 1, 2, 3$
via `count23` (with rational-interval and Ehrhart bridges to $[n/3, n/2]$ and $[n/2, 2n/3]$), and
concrete evaluation witnesses.

## Main declarations

* `PaperLib.RepresentationTheory.SymmetricGroup.symFinTwoWeightOne` (`_def`, `_le`),
  `symFinEquivBoxDiagram` (`colLen_`, `card_`, `_symm_apply`), `symSymFinTwoEquivBoxDiagram`
  (`card_`, `symFinTwoWeightOne_symSymFinTwoEquivBoxDiagram_symm`),
  `symSymFinTwoSubtypeEquivBoxDiagram` (`coe_*_apply`, `coe_*_symm_apply`).
* `PaperLib.RepresentationTheory.SymmetricGroup.hsymmPlethysm_fin_two_eq_sum_{boxDiagram,range}`,
  `coeff_hsymmPlethysm_fin_two{_of_finsupp,_single_add,,_eq_ite}`, `hsymmPlethysm_fin_two_comm`.
* `PaperLib.RepresentationTheory.SymmetricGroup.plethysmCoeff_twoRowDiagram{_zero,,_nat}`,
  `intCast_plethysmCoeff_ofPartition_twoRow`, `plethysmCoeff_ofPartition_twoRow`.
* `PaperLib.RepresentationTheory.SymmetricGroup.nonempty_equiv_symPlethysmRep_two_comm`,
  `plethysmCoeff_of_colLen_le_two_comm`, `plethysmCoeff_twoRowDiagram_comm`,
  `symPlethysmMult_of_colLen_le_two_comm`.
* `PaperLib.RepresentationTheory.SymmetricGroup.plethysmCoeff_eq_diagramKroneckerCoeff_rectangle`
  (`_transpose`), `plethysmCoeff_twoRowDiagram_eq_diagramKroneckerCoeff`,
  `plethysmCoeff_ofPartition_twoRow_eq_diagramKroneckerCoeff`.
* `PaperLib.RepresentationTheory.SymmetricGroup.polyQBinom_mul_polyQFactorial`,
  `polyQBinom_mul_prod_one_sub_X_pow`, `one_sub_X_mul_polyQBinom_mul_prod_one_sub_X_pow`,
  `one_sub_X_mul_polyQBinom_powerSeries_mul_prod`, `coeff_one_sub_X_mul_polyQBinom`,
  `coeff_one_sub_X_mul_polyQBinom_eq_plethysmCoeff`.
* `PaperLib.RepresentationTheory.SymmetricGroup.plethysmCoeff_{one,two}_{left,right}_twoRowDiagram`,
  `plethysmCoeff_two_left_eq_ratIccCount`.
* `PaperLib.RepresentationTheory.SymmetricGroup.count23` (`_def`, `_eq_card_pairs`,
  `_zero`..`_five`, `_add_{three,six,mul_six}`,
  `_eq_{ratIccCount,ehrCount}_{third_half,half_two_thirds}`), `count23Z` (`_def`, `_natCast`,
  `_of_neg`, `_nonneg`), `one_sub_X_pow_three_mul_mk_count23`,
  `one_sub_X_sq_mul_one_sub_X_cube_mul_mk_count23`, `coeff_X_pow_mul_mk_count23`,
  `intCast_plethysmCoeff_three_twoRowDiagram`, `intCast_plethysmCoeff_three_right_twoRowDiagram`,
  `plethysmCoeff_three_twoRowDiagram{_of_le,_eq_ratIccCount_of_le}`.
* Witnesses: `PaperLib.RepresentationTheory.SymmetricGroup.plethysmCoeff_three_four_seven_five`,
  `plethysmCoeff_three_four_six_six`, `plethysmCoeff_four_three_seven_five`,
  `plethysmCoeff_three_eight_fourteen_ten`, `plethysmCoeff_three_two_four_two`,
  `plethysmCoeff_two_three_{four_two,five_one}`.

## References

- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford Univ. Press, 1995
  (DOI `10.1093/oso/9780198534891.001.0001`).
- W. Fulton and J. Harris, *Representation Theory: A First Course*, Springer, 2004
  (DOI `10.1007/978-1-4612-0979-9`).
- G. E. Andrews, *The Theory of Partitions*, Cambridge Univ. Press, 1984
  (DOI `10.1017/cbo9780511608650`).
- R. M. Thrall, *On Symmetrized Kronecker Powers and the Structure of the Free Lie Ring*, Amer.
  J. Math. 64 (1942), 371–388 (DOI `10.2307/2371691`).
- J. J. Sylvester, *Proof of the hitherto undemonstrated fundamental theorem of invariants*,
  Philos. Mag. 5 (1878), 178–188 (DOI `10.1080/14786447808639408`).
- E. Vallejo, *Plane Partitions and Characters of the Symmetric Group*, J. Algebraic Combin. 11
  (2000), 79–88 (DOI `10.1023/a:1008795704190`).
-/

public section

namespace PaperLib.RepresentationTheory.SymmetricGroup

open Finset MvPolynomial TauCeti PaperLib.YoungDiagram _root_.YoungDiagram
open scoped BigOperators Polynomial

/-! ### Part 1: Box-Diagram Bijection and Two-Variable Monomial Expansion -/

section BoxBijection

/-- Total multiplicity of `1 : Fin 2` across the `d` degree-`k` factors in `u`. -/
def symFinTwoWeightOne {d k : ℕ} (u : Sym (Sym (Fin 2) k) d) : ℕ :=
  ((u : Multiset (Sym (Fin 2) k)).map
    fun s : Sym (Fin 2) k ↦ Multiset.count 1 (s : Multiset (Fin 2))).sum

/-- Unfolding identity for `PaperLib.RepresentationTheory.SymmetricGroup.symFinTwoWeightOne`. -/
theorem symFinTwoWeightOne_def {d k : ℕ} (u : Sym (Sym (Fin 2) k) d) :
    symFinTwoWeightOne u = ((u : Multiset (Sym (Fin 2) k)).map
      fun s : Sym (Fin 2) k ↦ Multiset.count 1 (s : Multiset (Fin 2))).sum := (rfl)

private lemma count_zero_add_count_one {k : ℕ} (s : Sym (Fin 2) k) :
    Multiset.count 0 (s : Multiset (Fin 2)) + Multiset.count 1 (s : Multiset (Fin 2)) = k := by
  simpa only [Fin.sum_univ_two] using (sum_subset (subset_univ (s : Multiset (Fin 2)).toFinset)
    fun i _ hi ↦ Multiset.count_eq_zero_of_notMem (by simpa using hi)).symm.trans
      ((Multiset.toFinset_sum_count_eq (s : Multiset (Fin 2))).trans s.property)

private lemma sum_count_zero_add_weightOne {d k : ℕ} (u : Sym (Sym (Fin 2) k) d) :
    ((u : Multiset (Sym (Fin 2) k)).map
      fun s : Sym (Fin 2) k ↦ Multiset.count 0 (s : Multiset (Fin 2))).sum +
      symFinTwoWeightOne u = d * k := by
  rw [symFinTwoWeightOne_def]
  have haux (m : Multiset (Sym (Fin 2) k)) :
      (m.map fun s : Sym (Fin 2) k ↦ Multiset.count 0 (s : Multiset (Fin 2))).sum +
        (m.map fun s : Sym (Fin 2) k ↦ Multiset.count 1 (s : Multiset (Fin 2))).sum =
        m.card * k := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons s m ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.succ_mul]
      have := count_zero_add_count_one s; omega
  exact (haux (u : Multiset (Sym (Fin 2) k))).trans (congrArg (· * k) u.property)

/-- Every `u : Sym (Sym (Fin 2) k) d` has total `1`-weight at most `d * k`. -/
theorem symFinTwoWeightOne_le {d k : ℕ} (u : Sym (Sym (Fin 2) k) d) :
    symFinTwoWeightOne u ≤ d * k := by have := sum_count_zero_add_weightOne u; omega

private def tailCount {d k : ℕ} (v : Sym (Fin (k + 1)) d) (j : ℕ) : ℕ :=
  ((v : Multiset (Fin (k + 1))).filter fun x : Fin (k + 1) ↦ j < (x : ℕ)).card

private lemma tailCount_antitone {d k : ℕ} (v : Sym (Fin (k + 1)) d) :
    Antitone (fun j : Fin k ↦ tailCount v j) := fun j₁ j₂ hle ↦ by
  suffices ∀ m : Multiset (Fin (k + 1)),
      (m.filter fun x : Fin (k + 1) ↦ (j₂ : ℕ) < (x : ℕ)).card ≤
        (m.filter fun x : Fin (k + 1) ↦ (j₁ : ℕ) < (x : ℕ)).card from this _
  intro m; induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih => simp only [Multiset.filter_cons]; split_ifs <;> simp_all <;> omega

private lemma sum_tailCount_eq_sum_val {k : ℕ} (m : Multiset (Fin (k + 1))) :
    ∑ j ∈ range k, (m.filter fun x : Fin (k + 1) ↦ j < (x : ℕ)).card = (m.map Fin.val).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ← ih]
    have hstep (j : ℕ) : ((x ::ₘ m).filter fun y : Fin (k + 1) ↦ j < (y : ℕ)).card =
        (if j < (x : ℕ) then 1 else 0) + (m.filter fun y : Fin (k + 1) ↦ j < (y : ℕ)).card := by
      rw [Multiset.filter_cons]; split_ifs <;> simp [add_comm]
    simp_rw [hstep, sum_add_distrib, ← card_filter]
    rw [show (range k).filter (fun j ↦ j < (x : ℕ)) = range (x : ℕ) from by
      ext j; simp only [mem_filter, mem_range]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩,
      card_range]

private lemma geCount_eq_count_add_succ {k : ℕ} (m : Multiset (Fin (k + 1))) (a : Fin (k + 1)) :
    (m.filter fun x : Fin (k + 1) ↦ (a : ℕ) ≤ (x : ℕ)).card =
      Multiset.count a m + (m.filter fun x : Fin (k + 1) ↦ (a : ℕ) + 1 ≤ (x : ℕ)).card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih =>
    rw [Multiset.filter_cons, Multiset.filter_cons, Multiset.count_cons, Multiset.card_add,
      Multiset.card_add]
    by_cases hxa : x = a
    · subst hxa
      rw [ite_eq_left rfl, ite_eq_left le_rfl, ite_eq_right (by omega : ¬ (x : ℕ) + 1 ≤ x)]
      simp only [Multiset.card_singleton, Multiset.card_zero]; omega
    · have : (x : ℕ) ≠ (a : ℕ) := fun h ↦ hxa (Fin.ext h)
      rw [ite_eq_right (Ne.symm hxa)]
      by_cases hlt : (a : ℕ) ≤ (x : ℕ)
      · rw [ite_eq_left hlt, ite_eq_left (by omega : (a : ℕ) + 1 ≤ x)]
        simp only [Multiset.card_singleton]; omega
      · rw [ite_eq_right hlt, ite_eq_right (by omega : ¬ (a : ℕ) + 1 ≤ x)]
        simp only [Multiset.card_zero]; omega

private def symFinToBoxDiagram {d k : ℕ} (v : Sym (Fin (k + 1)) d) : BoxDiagram d k :=
  ⟨(ofRowLensFin (fun j : Fin k ↦ tailCount v j) (tailCount_antitone v)).transpose,
    fitsInBox_iff.mpr ⟨by
      rw [colLen_transpose]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ le_rfl]; exact Nat.zero_le d
      · rw [rowLen_ofRowLensFin _ _ ⟨0, hk⟩]
        exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq v.property,
      by rw [rowLen_transpose]; exact colLen_zero_ofRowLensFin_le _ _⟩⟩

private lemma colLen_symFinToBoxDiagram {d k : ℕ} (v : Sym (Fin (k + 1)) d) (j : ℕ) :
    (symFinToBoxDiagram v).val.colLen j = tailCount v j := by
  change (ofRowLensFin _ _).transpose.colLen j = _; rw [colLen_transpose]
  by_cases hj : j < k
  · exact rowLen_ofRowLensFin _ _ ⟨j, hj⟩
  · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hj), tailCount, Multiset.filter_eq_nil.mpr
      fun x _ ↦ Nat.not_lt.mpr ((Nat.lt_succ_iff.mp x.isLt).trans
          (not_lt.mp hj)), Multiset.card_zero]

private def boxDiagramToSymFin {d k : ℕ} (lam : BoxDiagram d k) : Sym (Fin (k + 1)) d :=
  ⟨(univ : Finset (Fin d)).val.map
    fun i : Fin d ↦ (⟨lam.val.rowLen i, Nat.lt_succ_of_le (lam.rowLen_le i)⟩ : Fin (k +
        1)), by simp⟩

private lemma tailCount_boxDiagramToSymFin {d k : ℕ} (lam : BoxDiagram d k) (j : ℕ) :
    tailCount (boxDiagramToSymFin lam) j = lam.val.colLen j := by
  let f : Fin d → Fin (k + 1) := fun i ↦ ⟨lam.val.rowLen i, Nat.lt_succ_of_le (lam.rowLen_le i)⟩
  change (((univ : Finset (Fin d)).val.map f).filter fun x : Fin (k + 1) ↦ j < (x : ℕ)).card = _
  rw [Multiset.filter_map, Multiset.card_map]
  change (univ.filter fun i : Fin d ↦ j < lam.val.rowLen i).card = lam.val.colLen j
  have hcol : lam.val.colLen j ≤ d :=
    (lam.val.colLen_anti 0 j (Nat.zero_le j)).trans lam.colLen_zero_le
  rw [← card_range (lam.val.colLen j)]
  refine card_bij (fun i _ ↦ (i : ℕ))
    (fun i hi ↦ by
      rw [mem_range, ← mem_iff_lt_colLen]; exact mem_iff_lt_rowLen.mpr (mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Fin.ext h) fun n hn ↦ ⟨⟨n, (mem_range.mp hn).trans_le hcol⟩,
      mem_filter.mpr ⟨mem_univ _, mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (mem_range.mp hn))⟩,
      rfl⟩

/-- Explicit bijection between unordered `d`-tuples over `Fin (k + 1)` and `BoxDiagram d k`:
column `j` counts entries strictly exceeding `j`, and the inverse lists the `d` row lengths. -/
def symFinEquivBoxDiagram (d k : ℕ) : Sym (Fin (k + 1)) d ≃ BoxDiagram d k where
  toFun := symFinToBoxDiagram
  invFun := boxDiagramToSymFin
  left_inv v := Subtype.ext <| Multiset.ext.mpr fun a ↦ by
    have hge (m : ℕ) :
        ((boxDiagramToSymFin (symFinToBoxDiagram v) : Multiset (Fin (k + 1))).filter
          fun x : Fin (k + 1) ↦ m ≤ (x : ℕ)).card =
        ((v : Multiset (Fin (k + 1))).filter fun x : Fin (k + 1) ↦ m ≤ (x : ℕ)).card := by
      cases m with
      | zero =>
        simp only [Nat.zero_le, Multiset.filter_true]
        exact (boxDiagramToSymFin _).property.trans v.property.symm
      | succ j => exact (tailCount_boxDiagramToSymFin _ j).trans (colLen_symFinToBoxDiagram v j)
    have ha0 := hge a.val
    rw [geCount_eq_count_add_succ _ a, geCount_eq_count_add_succ _ a, hge (a.val + 1)] at ha0
    exact Nat.add_right_cancel ha0
  right_inv lam := Subtype.ext <| by
    rw [← lam.val.transpose_transpose,
      ← (symFinToBoxDiagram (boxDiagramToSymFin lam)).val.transpose_transpose]
    exact congrArg transpose <| rowLen_injective <| funext fun j ↦ by
      rw [rowLen_transpose, rowLen_transpose, colLen_symFinToBoxDiagram,
        tailCount_boxDiagramToSymFin]

/-- Column lengths of `symFinEquivBoxDiagram d k v` equal strict tail counts in `v`. -/
@[simp, grind =]
theorem colLen_symFinEquivBoxDiagram (d k : ℕ) (v : Sym (Fin (k + 1)) d) (j : ℕ) :
    (symFinEquivBoxDiagram d k v).val.colLen j =
      ((v : Multiset (Fin (k + 1))).filter fun x : Fin (k + 1) ↦ j < (x : ℕ)).card :=
  colLen_symFinToBoxDiagram v j

/-- The size of `symFinEquivBoxDiagram d k v` equals the sum of entries of `v`. -/
@[simp, grind =]
theorem card_symFinEquivBoxDiagram (d k : ℕ) (v : Sym (Fin (k + 1)) d) :
    (symFinEquivBoxDiagram d k v).val.card = ((v : Multiset (Fin (k + 1))).map Fin.val).sum := by
  change (ofRowLensFin _ _).transpose.card = _
  rw [card_transpose, card_eq_sum_range_rowLen _ (colLen_zero_ofRowLensFin_le _ _),
    ← sum_tailCount_eq_sum_val (v : Multiset (Fin (k + 1)))]
  exact sum_congr rfl fun j hj ↦ rowLen_ofRowLensFin _ _ ⟨j, mem_range.mp hj⟩

/-- Inverse of `symFinEquivBoxDiagram d k`: multiset of first `d` row lengths in `Fin (k + 1)`. -/
theorem symFinEquivBoxDiagram_symm_apply (d k : ℕ) (lam : BoxDiagram d k) :
    (((symFinEquivBoxDiagram d k).symm lam : Sym (Fin (k + 1)) d) : Multiset (Fin (k + 1))) =
      (univ : Finset (Fin d)).val.map
        fun i : Fin d ↦ (⟨lam.val.rowLen i, Nat.lt_succ_of_le (lam.rowLen_le i)⟩ : Fin (k + 1)) :=
  (rfl)

private noncomputable def symFinTwoCountOneEquiv (k : ℕ) : Sym (Fin 2) k ≃ Fin (k + 1) :=
  (symFinTwoEquiv k).trans ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩

private lemma coe_symFinTwoCountOneEquiv (k : ℕ) (s : Sym (Fin 2) k) :
    (symFinTwoCountOneEquiv k s : ℕ) = Multiset.count 1 (s : Multiset (Fin 2)) := by
  change (Fin.rev (symFinTwoEquiv k s) : ℕ) = _
  rw [Fin.val_rev, coe_symFinTwoEquiv_apply]; have := count_zero_add_count_one s; omega

/-- Explicit bijection `Sym (Sym (Fin 2) k) d ≃ BoxDiagram d k` recording `1`-multiplicities. -/
noncomputable def symSymFinTwoEquivBoxDiagram (d k : ℕ) : Sym (Sym (Fin 2) k) d ≃ BoxDiagram d k :=
  (Sym.equivCongr (symFinTwoCountOneEquiv k)).trans (symFinEquivBoxDiagram d k)

/-- `symSymFinTwoEquivBoxDiagram` preserves weight (`lam.1.card = symFinTwoWeightOne u`). -/
@[simp, grind =]
theorem card_symSymFinTwoEquivBoxDiagram (d k : ℕ) (u : Sym (Sym (Fin 2) k) d) :
    (symSymFinTwoEquivBoxDiagram d k u).val.card = symFinTwoWeightOne u := by
  rw [symSymFinTwoEquivBoxDiagram, Equiv.trans_apply, card_symFinEquivBoxDiagram,
    symFinTwoWeightOne_def, show ((Sym.equivCongr (symFinTwoCountOneEquiv k) u :
        Sym (Fin (k + 1)) d) : Multiset (Fin (k + 1))) =
      (u : Multiset (Sym (Fin 2) k)).map (symFinTwoCountOneEquiv k) from Sym.coe_map u _,
    Multiset.map_map]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun s _ ↦ coe_symFinTwoCountOneEquiv k s)

/-- The inverse `symSymFinTwoEquivBoxDiagram.symm` preserves total weight. -/
@[simp, grind =]
theorem symFinTwoWeightOne_symSymFinTwoEquivBoxDiagram_symm (d k : ℕ) (lam : BoxDiagram d k) :
    symFinTwoWeightOne ((symSymFinTwoEquivBoxDiagram d k).symm lam) = lam.val.card := by
  rw [← card_symSymFinTwoEquivBoxDiagram, Equiv.apply_symm_apply]

/-- Weight-`n` restriction: `{u // symFinTwoWeightOne u = n} ≃ {lam // lam.1.card = n}`. -/
noncomputable def symSymFinTwoSubtypeEquivBoxDiagram (d k n : ℕ) :
    {u : Sym (Sym (Fin 2) k) d // symFinTwoWeightOne u = n} ≃
      {lam : BoxDiagram d k // lam.val.card = n} :=
  Equiv.subtypeEquiv (symSymFinTwoEquivBoxDiagram d k) fun u ↦ by
    rw [card_symSymFinTwoEquivBoxDiagram]

@[simp, grind =]
theorem coe_symSymFinTwoSubtypeEquivBoxDiagram_apply (d k n : ℕ)
    (u : {u : Sym (Sym (Fin 2) k) d // symFinTwoWeightOne u = n}) :
    (symSymFinTwoSubtypeEquivBoxDiagram d k n u).val = symSymFinTwoEquivBoxDiagram d k u.val :=
        (rfl)

@[simp, grind =]
theorem coe_symSymFinTwoSubtypeEquivBoxDiagram_symm_apply (d k n : ℕ)
    (lam : {lam : BoxDiagram d k // lam.val.card = n}) :
    ((symSymFinTwoSubtypeEquivBoxDiagram d k n).symm lam).val =
      (symSymFinTwoEquivBoxDiagram d k).symm lam.val := (rfl)

private lemma prod_outer_sym_fin_two (R : Type*) [CommSemiring R] {d k : ℕ}
    (u : Sym (Sym (Fin 2) k) d) :
    ((u : Multiset (Sym (Fin 2) k)).map
      fun s : Sym (Fin 2) k ↦ ((s : Multiset (Fin 2)).map (X (R := R))).prod).prod =
      (X 0 : MvPolynomial (Fin 2) R) ^ (d * k - symFinTwoWeightOne u) *
        X 1 ^ symFinTwoWeightOne u := by
  have hs (s : Sym (Fin 2) k) : ((s : Multiset (Fin 2)).map (X (R := R))).prod =
      (X 0 : MvPolynomial (Fin 2) R) ^ Multiset.count 0 (s : Multiset (Fin 2)) *
        X 1 ^ Multiset.count 1 (s : Multiset (Fin 2)) := by
    rw [prod_multiset_map_count]
    simpa only [Fin.prod_univ_two] using prod_subset (subset_univ (s : Multiset (Fin 2)).toFinset)
      (f := fun i : Fin 2 ↦ (X i : MvPolynomial (Fin 2) R) ^ Multiset.count i (s : Multiset _))
      fun i _ hi ↦ by rw [Multiset.count_eq_zero_of_notMem (by simpa using hi), pow_zero]
  have haux (m : Multiset (Sym (Fin 2) k)) :
      (m.map fun s : Sym (Fin 2) k ↦ ((s : Multiset (Fin 2)).map (X (R := R))).prod).prod =
        (X 0 : MvPolynomial (Fin 2) R) ^
            (m.map fun s : Sym (Fin 2) k ↦ Multiset.count 0 (s : Multiset (Fin 2))).sum *
          X 1 ^ (m.map fun s : Sym (Fin 2) k ↦ Multiset.count 1 (s : Multiset (Fin 2))).sum := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons s m ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih, hs s, pow_add]; ring
  have hsum := sum_count_zero_add_weightOne u
  rw [haux (u : Multiset _), ← symFinTwoWeightOne_def,
    show ((u : Multiset _).map fun s : Sym (Fin 2) k ↦ Multiset.count 0 (s : Multiset (Fin 2))).sum
      = d * k - symFinTwoWeightOne u by omega]

/-- **Box-diagram expansion of two-variable plethysm**: over any commutative semiring `R`,
$h_d[h_k](X_0, X_1) = \sum_{\lambda \in \mathcal{B}(d, k)} X_0^{dk - |\lambda|} X_1^{|\lambda|}$. -/
theorem hsymmPlethysm_fin_two_eq_sum_boxDiagram (R : Type*) [CommSemiring R] (d k : ℕ) :
    hsymmPlethysm (Fin 2) R d k = ∑ lam : BoxDiagram d k,
      (X 0 : MvPolynomial (Fin 2) R) ^ (d * k - lam.val.card) * X 1 ^ lam.val.card := by
  rw [hsymmPlethysm_eq_sum]
  exact Fintype.sum_equiv (symSymFinTwoEquivBoxDiagram d k) _ _ fun u ↦ by
    rw [prod_outer_sym_fin_two R u, card_symSymFinTwoEquivBoxDiagram]

/-- **Grouped monomial expansion of two-variable plethysm**:
$h_d[h_k](X_0, X_1) = \sum_{n = 0}^{d k} p_n(d, k)\, X_0^{d k - n} X_1^n$. -/
theorem hsymmPlethysm_fin_two_eq_sum_range (R : Type*) [CommSemiring R] (d k : ℕ) :
    hsymmPlethysm (Fin 2) R d k = ∑ n ∈ range (d * k + 1),
      (boxPartitionCount n d k : R) • ((X 0 : MvPolynomial (Fin 2) R) ^ (d * k - n) * X 1 ^ n) := by
  rw [hsymmPlethysm_fin_two_eq_sum_boxDiagram,
    ← sum_fiberwise_of_maps_to (g := fun lam : BoxDiagram d k ↦ lam.val.card)
      (t := range (d * k + 1)) fun lam _ ↦ by
        rw [mem_range]; have := lam.card_add_card_dual; omega]
  exact sum_congr rfl fun n _ ↦ by
    rw [sum_congr rfl fun lam hlam ↦ by rw [(mem_filter.mp hlam).2], sum_const,
      ← boxPartitionCount_eq_card_filter, Nat.cast_smul_eq_nsmul]

/-- Coefficient of an exponent vector `m : Fin 2 →₀ ℕ` in `hsymmPlethysm (Fin 2) R d k`. -/
theorem coeff_hsymmPlethysm_fin_two_of_finsupp (R : Type*) [CommSemiring R] (d k : ℕ)
    (m : Fin 2 →₀ ℕ) :
    (hsymmPlethysm (Fin 2) R d k).coeff m =
      if m 0 + m 1 = d * k then (boxPartitionCount (m 1) d k : R) else 0 := by
  have hmul (a b : ℕ) : (X 0 : MvPolynomial (Fin 2) R) ^ a * X 1 ^ b =
      monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1 := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
  have hiff (a b : ℕ) : m = Finsupp.single 0 a + Finsupp.single 1 b ↔ a = m 0 ∧ b = m 1 :=
    ⟨fun h ↦ ⟨by simpa using DFunLike.congr_fun h.symm 0,
        by simpa using DFunLike.congr_fun h.symm 1⟩,
      fun ⟨ha, hb⟩ ↦ Finsupp.ext fun i ↦ by fin_cases i <;> simp [ha, hb]⟩
  rw [hsymmPlethysm_fin_two_eq_sum_range, coeff_sum]
  simp_rw [AddMonoidAlgebra.coeff_smul_apply, hmul, coeff_monomial, smul_eq_mul, hiff]
  by_cases hm : m 0 + m 1 = d * k
  · rw [ite_eq_left hm, sum_eq_single (m 1)]
    · simp [show d * k - m 1 = m 0 by omega]
    · intro n _ hne; simp [hne]
    · intro hn; exact absurd (mem_range.mpr (by omega)) hn
  · rw [ite_eq_right hm]; exact sum_eq_zero fun n hn ↦ by
      have := Nat.lt_succ_iff.mp (mem_range.mp hn)
      rw [ite_eq_right (by rintro ⟨h0, h1⟩; omega), mul_zero]

/-- Coefficient of $X_0^a X_1^b$ in `hsymmPlethysm (Fin 2) R d k`. -/
theorem coeff_hsymmPlethysm_fin_two_single_add (R : Type*) [CommSemiring R] (d k a b : ℕ) :
    (hsymmPlethysm (Fin 2) R d k).coeff (Finsupp.single 0 a + Finsupp.single 1 b) =
      if a + b = d * k then (boxPartitionCount b d k : R) else 0 := by
  rw [coeff_hsymmPlethysm_fin_two_of_finsupp]; simp

/-- Coefficient of $X_0^{dk - n} X_1^n$ in `hsymmPlethysm (Fin 2) R d k` ($0$ for $n > d k$). -/
theorem coeff_hsymmPlethysm_fin_two (R : Type*) [CommSemiring R] (d k n : ℕ) :
    (hsymmPlethysm (Fin 2) R d k).coeff (Finsupp.single 0 (d * k - n) + Finsupp.single 1 n) =
      (boxPartitionCount n d k : R) := by
  rw [coeff_hsymmPlethysm_fin_two_single_add]
  by_cases hn : n ≤ d * k
  · rw [ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega), boxPartitionCount_eq_zero_of_lt (not_le.mp hn), Nat.cast_zero]

/-- Conditional form of `coeff_hsymmPlethysm_fin_two` explicitly guarding $n \le d k$. -/
theorem coeff_hsymmPlethysm_fin_two_eq_ite (R : Type*) [CommSemiring R] (d k n : ℕ) :
    (hsymmPlethysm (Fin 2) R d k).coeff (Finsupp.single 0 (d * k - n) + Finsupp.single 1 n) =
      if n ≤ d * k then (boxPartitionCount n d k : R) else 0 := by
  rw [coeff_hsymmPlethysm_fin_two]
  by_cases hn : n ≤ d * k
  · rw [ite_eq_left hn]
  · rw [ite_eq_right hn, boxPartitionCount_eq_zero_of_lt (not_le.mp hn), Nat.cast_zero]

/-- **Two-variable polynomial Hermite reciprocity**: over any commutative semiring `R`,
$h_d[h_k](X_0, X_1) = h_k[h_d](X_0, X_1)$ for all $d, k \in \mathbb{N}$. -/
theorem hsymmPlethysm_fin_two_comm (R : Type*) [CommSemiring R] (d k : ℕ) :
    hsymmPlethysm (Fin 2) R d k = hsymmPlethysm (Fin 2) R k d := by
  rw [hsymmPlethysm_fin_two_eq_sum_boxDiagram, hsymmPlethysm_fin_two_eq_sum_boxDiagram]
  exact Fintype.sum_equiv (BoxDiagram.transposeEquiv d k) _ _ fun _ ↦ by simp [mul_comm d k]

end BoxBijection

/-! ### Part 2: Cayley--Sylvester Formula and Hermite Reciprocity -/

section CayleySylvester

private lemma alternant_fin_two_std :
    alternant (Fin 2) ℤ (fun j : Fin 2 ↦ 2 - 1 - (j : ℕ)) = X 0 - X 1 := by
  rw [alternant_def, Matrix.det_fin_two]; simp

private lemma X_eq_monomial_single (i : Fin 2) :
    (X i : MvPolynomial (Fin 2) ℤ) = monomial (Finsupp.single i 1) 1 := by
  simpa only [pow_one] using X_pow_eq_monomial (R := ℤ) (e := 1) (n := i)

private lemma coeff_twoRow_mul_alternant {d k r : ℕ} (hr : 2 * r ≤ d * k) :
    (plethysmCoeff d k (twoRowDiagram (d * k - r) r) : ℤ) =
      (boxPartitionCount r d k : ℤ) -
        (hsymmPlethysm (Fin 2) ℤ d k * X 1).coeff
          (Finsupp.single 0 (d * k - r + 1) + Finsupp.single 1 r) := by
  have h := coeff_hsymmPlethysm_mul_alternant (R := ℤ) 2 d k
    (colLen_zero_twoRowDiagram_le (d * k - r) r)
  have hβ : Finsupp.equivFunOnFinite.symm
      (fun j : Fin 2 ↦ (twoRowDiagram (d * k - r) r).betaNumber 2 j) =
      Finsupp.single 0 (d * k - r + 1) + Finsupp.single 1 r := by
    ext j; fin_cases j <;> simp [betaNumber_def, min_eq_right (by omega : r ≤ d * k - r)]
  have h0 : (hsymmPlethysm (Fin 2) ℤ d k * X 0).coeff
      (Finsupp.single 0 (d * k - r + 1) + Finsupp.single 1 r) = (boxPartitionCount r d k : ℤ) := by
    rw [X_eq_monomial_single 0,
      show Finsupp.single (0 : Fin 2) (d * k - r + 1) + Finsupp.single 1 r =
          (Finsupp.single 0 (d * k - r) + Finsupp.single 1 r) + Finsupp.single 0 1 by
        ext i; fin_cases i <;> simp,
      coeff_mul_monomial, mul_one, coeff_hsymmPlethysm_fin_two_single_add, ite_eq_left (by omega)]
  rw [alternant_fin_two_std, hβ, mul_sub, AddMonoidAlgebra.coeff_sub_apply, h0] at h
  exact h.symm

/-- **Cayley--Sylvester boundary case ($r = 0$)**: $p_{(dk)}^{d, k} = 1$. -/
@[simp, grind =]
theorem plethysmCoeff_twoRowDiagram_zero (d k : ℕ) :
    plethysmCoeff d k (twoRowDiagram (d * k) 0) = 1 := by
  refine Nat.cast_injective (R := ℤ) ?_
  have h := coeff_twoRow_mul_alternant (d := d) (k := k) (r := 0) (Nat.zero_le _)
  rw [Nat.sub_zero, boxPartitionCount_zero, Nat.cast_one, coeff_mul_X', ite_eq_right (by simp),
    sub_zero] at h
  exact h

/-- **Cayley--Sylvester formula (over $\mathbb{Z}$)**: for $1 \le r$ with $2 r \le d k$,
$p_{(dk - r, r)}^{d, k} = p_r(d, k) - p_{r - 1}(d, k)$. -/
theorem plethysmCoeff_twoRowDiagram {d k r : ℕ} (hr1 : 1 ≤ r) (hr : 2 * r ≤ d * k) :
    (plethysmCoeff d k (twoRowDiagram (d * k - r) r) : ℤ) =
      (boxPartitionCount r d k : ℤ) - (boxPartitionCount (r - 1) d k : ℤ) := by
  rw [coeff_twoRow_mul_alternant hr, X_eq_monomial_single 1,
    show Finsupp.single (0 : Fin 2) (d * k - r + 1) + Finsupp.single 1 r =
        (Finsupp.single 0 (d * k - r + 1) + Finsupp.single 1 (r - 1)) + Finsupp.single 1 1 by
      ext i; fin_cases i <;> simp; omega,
    coeff_mul_monomial, mul_one, coeff_hsymmPlethysm_fin_two_single_add, ite_eq_left (by omega)]

/-- **Cayley--Sylvester formula (in $\mathbb{N}$)**: valid without truncation under $2 r \le d k$
because $p_{r - 1}(d, k) \le p_r(d, k)$ (`boxPartitionCount_le_of_two_mul_le`). -/
theorem plethysmCoeff_twoRowDiagram_nat {d k r : ℕ} (hr : 2 * r ≤ d * k) :
    plethysmCoeff d k (twoRowDiagram (d * k - r) r) =
      if r = 0 then 1 else boxPartitionCount r d k - boxPartitionCount (r - 1) d k := by
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp
  · rw [ite_eq_right hrpos.ne']
    have := plethysmCoeff_twoRowDiagram hrpos hr
    have := boxPartitionCount_le_of_two_mul_le hrpos hr; omega

/-- Partition-indexed Cayley--Sylvester formula over $\mathbb{Z}$. -/
theorem intCast_plethysmCoeff_ofPartition_twoRow {d k r : ℕ} (hr1 : 1 ≤ r) (hr : 2 * r ≤ d * k) :
    (plethysmCoeff d k (ofPartition (Nat.Partition.twoRow (d * k) r hr)) : ℤ) =
      (boxPartitionCount r d k : ℤ) - (boxPartitionCount (r - 1) d k : ℤ) := by
  rw [ofPartition_twoRow (d * k) r hr, plethysmCoeff_twoRowDiagram hr1 hr]

/-- Partition-indexed Cayley--Sylvester formula in $\mathbb{N}$ (no underflow). -/
theorem plethysmCoeff_ofPartition_twoRow {d k r : ℕ} (hr : 2 * r ≤ d * k) :
    plethysmCoeff d k (ofPartition (Nat.Partition.twoRow (d * k) r hr)) =
      if r = 0 then 1 else boxPartitionCount r d k - boxPartitionCount (r - 1) d k := by
  rw [ofPartition_twoRow (d * k) r hr, plethysmCoeff_twoRowDiagram_nat hr]

/-- **Hermite reciprocity (1854), representation-level form**:
$\mathrm{Sym}^d(\mathrm{Sym}^k(\mathbb{C}^2)) \cong \mathrm{Sym}^k(\mathrm{Sym}^d(\mathbb{C}^2))$
as $\mathrm{GL}_2(\mathbb{C})$-representations. -/
theorem nonempty_equiv_symPlethysmRep_two_comm (d k : ℕ) :
    Nonempty ((symPlethysmRep 2 d k).Equiv (symPlethysmRep 2 k d)) := by
  let W := SymmetricPower ℂ (Fin d) (SymmetricPower ℂ (Fin k) (Fin 2 → ℂ))
  let W' := SymmetricPower ℂ (Fin k) (SymmetricPower ℂ (Fin d) (Fin 2 → ℂ))
  let _ : AddCommGroup W := inferInstance; let _ : AddCommGroup W' := inferInstance
  exact IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq (W := W) (W' := W')
    (isRationalRep_symPlethysmRep 2 d k) (isRationalRep_symPlethysmRep 2 k d) fun t ↦ by
      rw [char_symPlethysmRep_diagonal, char_symPlethysmRep_diagonal, hsymmPlethysm_fin_two_comm]

/-- **Hermite reciprocity, multiplicity form**: for every Young diagram $\mu$ with at most two rows
(unconditionally, without assuming $|\mu| = d k$), $p_\mu^{d, k} = p_\mu^{k, d}$. -/
theorem plethysmCoeff_of_colLen_le_two_comm {d k : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ 2) :
    plethysmCoeff d k μ = plethysmCoeff k d μ :=
  Nat.cast_injective (R := ℤ) <| by
    rw [← coeff_hsymmPlethysm_mul_alternant (R := ℤ) 2 d k hμ,
      ← coeff_hsymmPlethysm_mul_alternant (R := ℤ) 2 k d hμ, hsymmPlethysm_fin_two_comm]

/-- **Hermite reciprocity on `twoRowDiagram`**: $p_{(a, b)}^{d, k} = p_{(a, b)}^{k, d}$. -/
theorem plethysmCoeff_twoRowDiagram_comm (d k a b : ℕ) :
    plethysmCoeff d k (twoRowDiagram a b) = plethysmCoeff k d (twoRowDiagram a b) :=
  plethysmCoeff_of_colLen_le_two_comm (colLen_zero_twoRowDiagram_le a b)

/-- **Hermite reciprocity for `symPlethysmMult`** across arbitrary ambient dimension `n`. -/
theorem symPlethysmMult_of_colLen_le_two_comm (n d k : ℕ) {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ 2) : symPlethysmMult n d k μ = symPlethysmMult n k d μ := by
  rw [symPlethysmMult_eq_ite_plethysmCoeff, symPlethysmMult_eq_ite_plethysmCoeff,
    plethysmCoeff_of_colLen_le_two_comm hμ]

end CayleySylvester

/-! ### Part 3: Plethysm--Rectangular Kronecker Correspondence -/

section RectangularKroneckerBridge

/-- **Vallejo / Macdonald plethysm--Kronecker bridge**: for every Young diagram $\mu$ with at most
two rows, $p_\mu^{a, b} = g_{(b^a), (b^a), \mu}$ (both sides vanish when $|\mu| \ne a b$). -/
theorem plethysmCoeff_eq_diagramKroneckerCoeff_rectangle {a b : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ 2) :
    plethysmCoeff a b μ = diagramKroneckerCoeff (rect a b) (rect a b) μ := by
  by_cases hcard : μ.card = a * b
  · have hself : twoRowDiagram (μ.rowLen 0) (μ.rowLen 1) = μ := twoRowDiagram_self hμ
    have hanti : μ.rowLen 1 ≤ μ.rowLen 0 := μ.rowLen_anti 0 1 (Nat.zero_le 1)
    have hsum : μ.rowLen 0 + μ.rowLen 1 = a * b := by
      have hc := card_twoRowDiagram_of_le hanti; rw [hself, hcard] at hc; exact hc.symm
    have hr : 2 * μ.rowLen 1 ≤ a * b := by omega
    rw [show μ = twoRowDiagram (a * b - μ.rowLen 1) (μ.rowLen 1) by
        rw [show a * b - μ.rowLen 1 = μ.rowLen 0 by omega, hself],
      plethysmCoeff_twoRowDiagram_nat hr, diagramKroneckerCoeff_rectangle_twoRow_nat hr]
  · rw [plethysmCoeff_eq_zero_of_card_ne hcard,
      diagramKroneckerCoeff_eq_zero_of_card_ne_right (by rw [card_rect]; exact Ne.symm hcard)]

/-- Transposed-rectangle variant: $p_\mu^{a, b} = g_{(a^b), (a^b), \mu}$ for $\ell(\mu) \le 2$. -/
theorem plethysmCoeff_eq_diagramKroneckerCoeff_rectangle_transpose {a b : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ 2) :
    plethysmCoeff a b μ = diagramKroneckerCoeff (rect b a) (rect b a) μ := by
  rw [plethysmCoeff_eq_diagramKroneckerCoeff_rectangle hμ, diagramKroneckerCoeff_rectangle_comm]

/-- Explicit `twoRowDiagram` specialization of the plethysm--Kronecker bridge. -/
theorem plethysmCoeff_twoRowDiagram_eq_diagramKroneckerCoeff (a b c d : ℕ) :
    plethysmCoeff a b (twoRowDiagram c d) =
      diagramKroneckerCoeff (rect a b) (rect a b) (twoRowDiagram c d) :=
  plethysmCoeff_eq_diagramKroneckerCoeff_rectangle (colLen_zero_twoRowDiagram_le c d)

/-- Explicit `Nat.Partition.twoRow` specialization of the plethysm--Kronecker bridge. -/
theorem plethysmCoeff_ofPartition_twoRow_eq_diagramKroneckerCoeff {a b r : ℕ}
    (hr : 2 * r ≤ a * b) :
    plethysmCoeff a b (ofPartition (Nat.Partition.twoRow (a * b) r hr)) =
      diagramKroneckerCoeff (rect a b) (rect a b)
        (ofPartition (Nat.Partition.twoRow (a * b) r hr)) := by
  rw [ofPartition_twoRow (a * b) r hr, plethysmCoeff_twoRowDiagram_eq_diagramKroneckerCoeff]

end RectangularKroneckerBridge

/-! ### Part 4: Universal $q$-Binomial Generating Identity -/

section QBinomGenerating

private lemma qFactorial_add_eq_mul_prod_Icc {A : Type*} [CommSemiring A] (q : A) (m d : ℕ) :
    QAnalogue.qFactorial q (m + d) =
      QAnalogue.qFactorial q m * ∏ i ∈ Icc 1 d, QAnalogue.qInt q (m + i) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, QAnalogue.qFactorial_succ, ih, prod_Icc_succ_top (Nat.succ_pos d), mul_assoc]
    rfl

/-- Over any commutative ring `R`, cancelling the regular polynomial $q$-factorial $[m]_X!$ yields
$\binom{d + m}{d}_X [d]_X! = \prod_{i = 1}^d [m + i]_X$. -/
theorem polyQBinom_mul_polyQFactorial (R : Type*) [CommRing R] (d m : ℕ) :
    QAnalogue.polyQBinom R (d + m) d * QAnalogue.polyQFactorial R d =
      ∏ i ∈ Icc 1 d, QAnalogue.polyQInt R (m + i) := by
  refine (QAnalogue.isRegular_polyQFactorial R m).right ?_; dsimp only
  have hq := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial (Polynomial.X : R[X])
    (Nat.le_add_right d m)
  rw [Nat.add_sub_cancel_left] at hq
  change QAnalogue.polyQBinom R (d + m) d * QAnalogue.polyQFactorial R d *
      QAnalogue.polyQFactorial R m = _
  rw [QAnalogue.polyQBinom_def, QAnalogue.polyQFactorial_def, QAnalogue.polyQFactorial_def, hq,
    add_comm d m, qFactorial_add_eq_mul_prod_Icc, mul_comm]; congr 1

/-- **Universal polynomial $q$-binomial product identity**: over any commutative ring `R`,
$\binom{d + m}{d}_X \prod_{i = 1}^d (1 - X^i) = \prod_{i = 1}^d (1 - X^{m + i})$. -/
theorem polyQBinom_mul_prod_one_sub_X_pow (R : Type*) [CommRing R] (d m : ℕ) :
    QAnalogue.polyQBinom R (d + m) d * ∏ i ∈ Icc 1 d, (1 - (Polynomial.X : R[X]) ^ i) =
      ∏ i ∈ Icc 1 d, (1 - (Polynomial.X : R[X]) ^ (m + i)) := by
  have hpow : (1 - (Polynomial.X : R[X])) ^ d = ∏ _i ∈ Icc 1 d, (1 - (Polynomial.X : R[X])) := by
    rw [prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  have h1 : ∏ i ∈ Icc 1 d, (1 - (Polynomial.X : R[X]) ^ i) =
      (1 - Polynomial.X) ^ d * QAnalogue.polyQFactorial R d := by
    rw [QAnalogue.polyQFactorial_def, QAnalogue.qFactorial_eq_prod_Icc, hpow, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ ↦ (QAnalogue.one_sub_mul_qInt _ i).symm
  have h2 : ∏ i ∈ Icc 1 d, (1 - (Polynomial.X : R[X]) ^ (m + i)) =
      (1 - Polynomial.X) ^ d * ∏ i ∈ Icc 1 d, QAnalogue.polyQInt R (m + i) := by
    rw [hpow, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ ↦ by rw [QAnalogue.polyQInt_def, QAnalogue.one_sub_mul_qInt]
  rw [h1, h2, mul_left_comm, polyQBinom_mul_polyQFactorial]

/-- Splitting off the $i = 1$ factor $(1 - X)$ for $1 \le d$:
$((1 - X) \binom{d + m}{d}_X) \prod_{i = 2}^d (1 - X^i) = \prod_{i = 1}^d (1 - X^{m + i})$. -/
theorem one_sub_X_mul_polyQBinom_mul_prod_one_sub_X_pow (R : Type*) [CommRing R] {d : ℕ}
    (hd : 1 ≤ d) (m : ℕ) :
    ((1 - Polynomial.X) * QAnalogue.polyQBinom R (d + m) d) *
        ∏ i ∈ Icc 2 d, (1 - (Polynomial.X : R[X]) ^ i) =
      ∏ i ∈ Icc 1 d, (1 - (Polynomial.X : R[X]) ^ (m + i)) := by
  have hsplit : ∏ i ∈ Icc 1 d, (1 - (Polynomial.X : R[X]) ^ i) =
      (1 - Polynomial.X) * ∏ i ∈ Icc 2 d, (1 - (Polynomial.X : R[X]) ^ i) := by
    rw [show Icc 1 d = insert 1 (Icc 2 d) by ext i; simp only [mem_Icc, mem_insert]; omega,
      prod_insert (by simp), pow_one]
  rw [mul_comm (1 - Polynomial.X), mul_assoc, ← hsplit, polyQBinom_mul_prod_one_sub_X_pow]

/-- **Two-row generating series identity in `PowerSeries R`**: for $1 \le d$,
$(1 - X)\binom{d + m}{d}_X \cdot \prod_{i = 2}^d (1 - X^i) = \prod_{i = 1}^d (1 - X^{m + i})$. -/
theorem one_sub_X_mul_polyQBinom_powerSeries_mul_prod (R : Type*) [CommRing R] {d : ℕ}
    (hd : 1 ≤ d) (m : ℕ) :
    (((1 - Polynomial.X) * QAnalogue.polyQBinom R (d + m) d : R[X]) : PowerSeries R) *
        ∏ i ∈ Icc 2 d, (1 - (PowerSeries.X : PowerSeries R) ^ i) =
      ∏ i ∈ Icc 1 d, (1 - (PowerSeries.X : PowerSeries R) ^ (m + i)) := by
  have h := congrArg (Polynomial.coeToPowerSeries.ringHom (R := R))
    (one_sub_X_mul_polyQBinom_mul_prod_one_sub_X_pow R hd m)
  rw [map_mul, Polynomial.coeToPowerSeries.ringHom_apply, map_prod, map_prod] at h
  simpa only [map_sub, map_one, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_X] using h

/-- Exact coefficient of $X^r$ in $(1 - X) \binom{d + m}{d}_X \in \mathbb{Z}[X]$. -/
theorem coeff_one_sub_X_mul_polyQBinom (d m r : ℕ) :
    ((1 - Polynomial.X) * QAnalogue.polyQBinom ℤ (d + m) d).coeff r =
      if r = 0 then 1
      else (boxPartitionCount r d m : ℤ) - (boxPartitionCount (r - 1) d m : ℤ) := by
  rw [sub_mul, one_mul, Polynomial.coeff_sub]
  rcases r with _ | r
  · simp [coeff_polyQBinom]
  · simp [Polynomial.coeff_X_mul, coeff_polyQBinom]

/-- For $2 r \le d m$, the $r$-th coefficient of $(1 - X) \binom{d + m}{d}_X$ equals
$p_{(dm - r, r)}^{d, m}$. -/
theorem coeff_one_sub_X_mul_polyQBinom_eq_plethysmCoeff {d m r : ℕ} (hr : 2 * r ≤ d * m) :
    ((1 - Polynomial.X) * QAnalogue.polyQBinom ℤ (d + m) d).coeff r =
      (plethysmCoeff d m (twoRowDiagram (d * m - r) r) : ℤ) := by
  rw [coeff_one_sub_X_mul_polyQBinom]
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp
  · rw [ite_eq_right hrpos.ne', plethysmCoeff_twoRowDiagram hrpos hr]

end QBinomGenerating

/-! ### Part 5: Closed Formulas for $d = 1, 2, 3$ and Lattice-Point Bridges -/

section ClosedFormulas

/-- Closed formula for $d = 1$: for $2 r \le k$, $p_{(k - r, r)}^{1, k} = \mathbf{1}_{r = 0}$. -/
theorem plethysmCoeff_one_left_twoRowDiagram {k r : ℕ} (hr : 2 * r ≤ k) :
    plethysmCoeff 1 k (twoRowDiagram (k - r) r) = if r = 0 then 1 else 0 := by
  have h := plethysmCoeff_twoRowDiagram_nat (d := 1) (k := k) (r := r) (by omega)
  rw [one_mul] at h; rw [h]
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp
  · rw [ite_eq_right hrpos.ne', ite_eq_right hrpos.ne', boxPartitionCount_one_left,
      boxPartitionCount_one_left, ite_eq_left (by omega), ite_eq_left (by omega), Nat.sub_self]

/-- Closed formula for $k = 1$: for $2 r \le d$, $p_{(d - r, r)}^{d, 1} = \mathbf{1}_{r = 0}$. -/
theorem plethysmCoeff_one_right_twoRowDiagram {d r : ℕ} (hr : 2 * r ≤ d) :
    plethysmCoeff d 1 (twoRowDiagram (d - r) r) = if r = 0 then 1 else 0 := by
  rw [plethysmCoeff_twoRowDiagram_comm, plethysmCoeff_one_left_twoRowDiagram hr]

/-- Closed formula for $d = 2$: for $r \le k$, $p_{(2k - r, r)}^{2, k} = \mathbf{1}_{2 \mid r}$. -/
theorem plethysmCoeff_two_left_twoRowDiagram {k r : ℕ} (hr : r ≤ k) :
    plethysmCoeff 2 k (twoRowDiagram (2 * k - r) r) = if Even r then 1 else 0 := by
  rw [plethysmCoeff_twoRowDiagram_nat (by omega)]
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp
  · rw [ite_eq_right hrpos.ne', boxPartitionCount_two_left_of_le hr,
      boxPartitionCount_two_left_of_le (by omega)]
    by_cases hev : Even r
    · obtain ⟨t, rfl⟩ := hev; rw [ite_eq_left ⟨t, rfl⟩]; omega
    · rw [ite_eq_right hev]; rw [Nat.even_iff] at hev; omega

/-- Closed formula for $k = 2$: for $r \le d$, $p_{(2d - r, r)}^{d, 2} = \mathbf{1}_{2 \mid r}$. -/
theorem plethysmCoeff_two_right_twoRowDiagram {d r : ℕ} (hr : r ≤ d) :
    plethysmCoeff d 2 (twoRowDiagram (2 * d - r) r) = if Even r then 1 else 0 := by
  rw [plethysmCoeff_twoRowDiagram_comm, plethysmCoeff_two_left_twoRowDiagram hr]

/-- Lattice-point bridge for $d = 2$: $p_{(2k - r, r)}^{2, k}$ counts integers in $[r/2, r/2]$. -/
theorem plethysmCoeff_two_left_eq_ratIccCount {k r : ℕ} (hr : r ≤ k) :
    plethysmCoeff 2 k (twoRowDiagram (2 * k - r) r) =
      LatticePolytope.ratIccCount ((r : ℚ) / 2) ((r : ℚ) / 2) := by
  rw [plethysmCoeff_two_left_twoRowDiagram hr, LatticePolytope.ratIccCount_self_half]

/-! #### The $(2, 3)$-coin counting function `count23` -/

/-- Number of nonnegative integer solutions $(a, b) \in \mathbb{N}^2$ to $2 a + 3 b = n$. -/
def count23 (n : ℕ) : ℕ := ((range (n / 3 + 1)).filter fun b ↦ Even (n - 3 * b)).card

/-- Unfolding identity for `PaperLib.RepresentationTheory.SymmetricGroup.count23`. -/
theorem count23_def (n : ℕ) :
    count23 n = ((range (n / 3 + 1)).filter fun b ↦ Even (n - 3 * b)).card := (rfl)

/-- `count23 n` counts pairs $(a, b) \in \{0, \dots, n\}^2$ satisfying $2 a + 3 b = n$. -/
theorem count23_eq_card_pairs (n : ℕ) :
    count23 n = ((range (n + 1) ×ˢ range (n + 1)).filter fun p ↦ 2 * p.1 + 3 * p.2 = n).card := by
  rw [count23_def]
  refine card_bij (fun b _ ↦ ((n - 3 * b) / 2, b))
    (fun b hb ↦ by
      rw [mem_filter, mem_range] at hb; obtain ⟨t, ht⟩ := hb.2
      rw [mem_filter, mem_product, mem_range, mem_range]; exact ⟨⟨by omega, by omega⟩, by omega⟩)
    (fun _ _ _ _ h ↦ (Prod.mk.inj h).2) fun p hp ↦ by
      rw [mem_filter, mem_product, mem_range, mem_range] at hp
      exact ⟨p.2, mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨p.1, by omega⟩⟩,
        Prod.ext (by omega) rfl⟩

@[simp, grind =] theorem count23_zero : count23 0 = 1 := by decide

@[simp, grind =] theorem count23_one : count23 1 = 0 := by decide

@[simp, grind =] theorem count23_two : count23 2 = 1 := by decide

@[simp, grind =] theorem count23_three : count23 3 = 1 := by decide

@[simp, grind =] theorem count23_four : count23 4 = 1 := by decide

@[simp, grind =] theorem count23_five : count23 5 = 1 := by decide

/-- Period-$3$ parity recurrence: $c(n + 3) = c(n) + \mathbf{1}_{2 \mid (n + 3)}$. -/
theorem count23_add_three (n : ℕ) :
    count23 (n + 3) = count23 n + if Even (n + 3) then 1 else 0 := by
  rw [count23_def, count23_def, card_filter, card_filter,
    show (n + 3) / 3 + 1 = (n / 3 + 1) + 1 by omega, sum_range_succ']
  exact congrArg (· + _) (sum_congr rfl fun b _ ↦ by
    rw [show n + 3 - 3 * (b + 1) = n - 3 * b by omega])

/-- **Quasi-polynomial period-$6$ step**: $c(n + 6) = c(n) + 1$ for every $n \in \mathbb{N}$. -/
theorem count23_add_six (n : ℕ) : count23 (n + 6) = count23 n + 1 := by
  rw [show n + 6 = (n + 3) + 3 by omega, count23_add_three, count23_add_three]
  by_cases h : Even n
  · rw [ite_eq_right (by rw [Nat.even_iff] at h ⊢; omega),
      ite_eq_left (by rw [Nat.even_iff] at h ⊢; omega)]
  · rw [ite_eq_left (by rw [Nat.even_iff] at h ⊢; omega),
      ite_eq_right (by rw [Nat.even_iff] at h ⊢; omega)]

/-- Iterated period-$6$ shift: $c(n + 6 q) = c(n) + q$. -/
theorem count23_add_mul_six (n q : ℕ) : count23 (n + 6 * q) = count23 n + q := by
  induction q with
  | zero => simp
  | succ q ih => rw [show n + 6 * (q + 1) = (n + 6 * q) + 6 by omega, count23_add_six, ih]; omega

/-- First rational-interval lattice-point bridge: `count23 n` counts integers in $[n/3, n/2]$. -/
theorem count23_eq_ratIccCount_third_half (n : ℕ) :
    count23 n = LatticePolytope.ratIccCount ((n : ℚ) / 3) ((n : ℚ) / 2) := by
  have hadd (k : ℕ) : LatticePolytope.ratIccCount (((k + 6 : ℕ) : ℚ) / 3)
        (((k + 6 : ℕ) : ℚ) / 2) =
      LatticePolytope.ratIccCount ((k : ℚ) / 3) ((k : ℚ) / 2) + 1 :=
    Nat.cast_injective (R := ℤ) <| by
    rw [Nat.cast_add (LatticePolytope.ratIccCount _ _) 1, Nat.cast_one,
      LatticePolytope.ratIccCount_intCast_of_le (by linarith [Nat.cast_nonneg (α := ℚ) (k + 6)]),
      LatticePolytope.ratIccCount_intCast_of_le (by linarith [Nat.cast_nonneg (α := ℚ) k]),
      show ((k + 6 : ℕ) : ℚ) / 3 = (k : ℚ) / 3 + ((2 : ℤ) : ℚ) by push_cast; ring,
      show ((k + 6 : ℕ) : ℚ) / 2 = (k : ℚ) / 2 + ((3 : ℤ) : ℚ) by push_cast; ring,
      Int.ceil_add_intCast, Int.floor_add_intCast]; ring
  have hbase : ∀ r < 6, count23 r = LatticePolytope.ratIccCount ((r : ℚ) / 3) ((r : ℚ) / 2) := by
    intro r hr; interval_cases r <;>
      simp only [count23_zero, count23_one, count23_two, count23_three, count23_four, count23_five,
        LatticePolytope.ratIccCount_eq_toNat] <;> norm_num
  have hstep (q r : ℕ) : LatticePolytope.ratIccCount (((r + 6 * q : ℕ) : ℚ) / 3)
        (((r + 6 * q : ℕ) : ℚ) / 2) =
      LatticePolytope.ratIccCount ((r : ℚ) / 3) ((r : ℚ) / 2) + q := by
    induction q with
    | zero => simp
    | succ q ih => rw [show r + 6 * (q + 1) = (r + 6 * q) + 6 by omega, hadd, ih]; omega
  rw [show n = n % 6 + 6 * (n / 6) by omega, count23_add_mul_six,
    hbase (n % 6) (Nat.mod_lt n (by decide)), ← hstep (n / 6) (n % 6)]

/-- **Second rational-interval lattice-point bridge**: reflecting $z \mapsto n - z$ identifies
`count23 n` with the number of integers in $[n/2, 2n/3]$. -/
theorem count23_eq_ratIccCount_half_two_thirds (n : ℕ) :
    count23 n = LatticePolytope.ratIccCount ((n : ℚ) / 2) (2 * (n : ℚ) / 3) := by
  have hmem (lo hi : ℚ) (z : ℤ) (hz : z ∈ LatticePolytope.ratIccLatticeSet lo hi) :
      (n : ℤ) - z ∈ LatticePolytope.ratIccLatticeSet ((n : ℚ) - hi) ((n : ℚ) - lo) := by
    have h := LatticePolytope.mem_ratIccLatticeSet_iff.mp hz
    exact LatticePolytope.mem_ratIccLatticeSet_iff.mpr
      ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hlo : (n : ℚ) - (n : ℚ) / 2 = (n : ℚ) / 2 := by ring
  have hhi : (n : ℚ) - (n : ℚ) / 3 = 2 * (n : ℚ) / 3 := by ring
  rw [count23_eq_ratIccCount_third_half, LatticePolytope.ratIccCount_def,
    LatticePolytope.ratIccCount_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine Nat.card_congr ⟨fun z ↦ ⟨(n : ℤ) - z.val, by
      have h := hmem _ _ z.val z.property; rwa [hlo, hhi] at h⟩,
    fun z ↦ ⟨(n : ℤ) - z.val, by
      have h := hmem _ _ z.val z.property; rw [show (n : ℚ) - 2 * (n : ℚ) / 3 = (n : ℚ) / 3 by ring,
        show (n : ℚ) - (n : ℚ) / 2 = (n : ℚ) / 2 by ring] at h; exact h⟩,
    fun z ↦ Subtype.ext (by ring), fun z ↦ Subtype.ext (by ring)⟩

/-- **Ehrhart bridge** for $[1/3, 1/2] \subset \mathbb{R}^1$: `count23 n` is its $n$-th Ehrhart
value. -/
theorem count23_eq_ehrCount_third_half (n : ℕ) :
    count23 n = LatticePolytope.ehrCount
      {x : Fin 1 → ℝ | (((1 / 3 : ℚ) : ℝ)) ≤ x 0 ∧ x 0 ≤ (((1 / 2 : ℚ) : ℝ))} n := by
  rw [LatticePolytope.ehrCount_ratIcc (by norm_num : (1 / 3 : ℚ) ≤ 1 / 2),
    count23_eq_ratIccCount_third_half]; congr 1 <;> ring

/-- **Ehrhart bridge** for $[1/2, 2/3] \subset \mathbb{R}^1$: `count23 n` is its $n$-th Ehrhart
value. -/
theorem count23_eq_ehrCount_half_two_thirds (n : ℕ) :
    count23 n = LatticePolytope.ehrCount
      {x : Fin 1 → ℝ | (((1 / 2 : ℚ) : ℝ)) ≤ x 0 ∧ x 0 ≤ (((2 / 3 : ℚ) : ℝ))} n := by
  rw [LatticePolytope.ehrCount_ratIcc (by norm_num : (1 / 2 : ℚ) ≤ 2 / 3),
    count23_eq_ratIccCount_half_two_thirds]; congr 1 <;> ring

/-- First factor cancellation:
$(1 - X^3) \sum_{n \ge 0} c_n X^n = \sum_{n \ge 0} \mathbf{1}_{2 \mid n} X^n$ in $\mathbb{Z}[[X]]$.
-/
theorem one_sub_X_pow_three_mul_mk_count23 :
    (1 - (PowerSeries.X : PowerSeries ℤ) ^ 3) * PowerSeries.mk (fun n ↦ (count23 n : ℤ)) =
      PowerSeries.mk (fun n ↦ if Even n then (1 : ℤ) else 0) := by
  ext n; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    PowerSeries.coeff_X_pow_mul']
  by_cases hn : 3 ≤ n
  · rw [ite_eq_left hn, PowerSeries.coeff_mk]
    have h := congrArg Int.ofNat (count23_add_three (n - 3))
    rw [show n - 3 + 3 = n by omega] at h
    by_cases hev : Even n <;> simp [hev] at h ⊢ <;> omega
  · rw [ite_eq_right hn, sub_zero]; interval_cases n <;> decide

/-- **Generating series identity for `count23`**:
$(1 - X^2)(1 - X^3) \sum_{n \ge 0} c_n X^n = 1$ in $\mathbb{Z}[[X]]$. -/
theorem one_sub_X_sq_mul_one_sub_X_cube_mul_mk_count23 :
    (1 - (PowerSeries.X : PowerSeries ℤ) ^ 2) * (1 - (PowerSeries.X : PowerSeries ℤ) ^ 3) *
        PowerSeries.mk (fun n ↦ (count23 n : ℤ)) = 1 := by
  rw [mul_assoc, one_sub_X_pow_three_mul_mk_count23]
  ext n; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_one]
  by_cases hn : 2 ≤ n
  · rw [ite_eq_left hn, PowerSeries.coeff_mk,
      show (if n = 0 then (1 : ℤ) else 0) = 0 from ite_eq_right (by omega)]
    by_cases hev : Even n
    · rw [ite_eq_left hev, ite_eq_left (by rw [Nat.even_iff] at hev ⊢; omega), sub_self]
    · rw [ite_eq_right hev, ite_eq_right (by rw [Nat.even_iff] at hev ⊢; omega), sub_self]
  · rw [ite_eq_right hn, sub_zero]; interval_cases n <;> decide

/-- Integer-indexed extension of `count23`, extended by `0` on negative integers. -/
def count23Z (n : ℤ) : ℤ := if 0 ≤ n then (count23 n.toNat : ℤ) else 0

/-- Unfolding identity for `PaperLib.RepresentationTheory.SymmetricGroup.count23Z`. -/
theorem count23Z_def (n : ℤ) :
    count23Z n = if 0 ≤ n then (count23 n.toNat : ℤ) else 0 := (rfl)

/-- On nonnegative integers `n : ℕ`, `count23Z` agrees with `count23`. -/
@[simp, grind =]
theorem count23Z_natCast (n : ℕ) : count23Z (n : ℤ) = (count23 n : ℤ) := by simp [count23Z_def]

/-- `count23Z` vanishes on negative integers. -/
@[simp, grind =]
theorem count23Z_of_neg {n : ℤ} (hn : n < 0) : count23Z n = 0 := by
  rw [count23Z_def, ite_eq_right (not_le.mpr hn)]

/-- `count23Z` is always nonnegative. -/
theorem count23Z_nonneg (n : ℤ) : 0 ≤ count23Z n := by rw [count23Z_def]; split_ifs <;> positivity

/-- Extracting `[X^r]` from $X^s \cdot \sum c_n X^n$ gives `count23Z (r - s)`. -/
theorem coeff_X_pow_mul_mk_count23 (s r : ℕ) :
    PowerSeries.coeff r
        ((PowerSeries.X : PowerSeries ℤ) ^ s * PowerSeries.mk (fun n ↦ (count23 n : ℤ))) =
      count23Z ((r : ℤ) - s) := by
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases h : s ≤ r
  · rw [ite_eq_left h, PowerSeries.coeff_mk, show (r : ℤ) - s = ((r - s : ℕ) : ℤ) by omega,
      count23Z_natCast]
  · rw [ite_eq_right h, count23Z_of_neg (by omega)]

/-- **Closed cubic plethysm formula ($d = 3$)**: for all $m, r \in \mathbb{N}$ with
$2 r \le 3 m$,
$p_{(3m - r, r)}^{3, m} = c_r - c_{r - m - 1} - c_{r - m - 2} - c_{r - m - 3}$,
where $c_n = \mathrm{count23Z}(n)$ vanishes for $n < 0$. -/
theorem intCast_plethysmCoeff_three_twoRowDiagram {m r : ℕ} (hr : 2 * r ≤ 3 * m) :
    (plethysmCoeff 3 m (twoRowDiagram (3 * m - r) r) : ℤ) =
      count23Z r - count23Z ((r : ℤ) - m - 1) - count23Z ((r : ℤ) - m - 2) -
        count23Z ((r : ℤ) - m - 3) := by
  let X' : PowerSeries ℤ := PowerSeries.X
  let F : PowerSeries ℤ := PowerSeries.mk (fun n ↦ (count23 n : ℤ))
  have hG : (((1 - Polynomial.X) * QAnalogue.polyQBinom ℤ (3 + m) 3 : ℤ[X]) : PowerSeries ℤ) =
      (1 - X' ^ (m + 1)) * (1 - X' ^ (m + 2)) * (1 - X' ^ (m + 3)) * F := by
    have hmul := congrArg (· * F)
      (one_sub_X_mul_polyQBinom_powerSeries_mul_prod ℤ (d := 3) (by decide) m)
    rw [show ∏ i ∈ Icc 2 3, (1 - X' ^ i) = (1 - X' ^ 2) * (1 - X' ^ 3) by
          rw [show Icc 2 3 = {2, 3} by decide, prod_pair (by decide)],
      show ∏ i ∈ Icc 1 3, (1 - X' ^ (m + i)) =
          (1 - X' ^ (m + 1)) * (1 - X' ^ (m + 2)) * (1 - X' ^ (m + 3)) by
          rw [show Icc 1 3 = {1, 2, 3} by decide, prod_insert (by decide), prod_pair (by decide),
            mul_assoc],
      mul_assoc _ ((1 - X' ^ 2) * _), one_sub_X_sq_mul_one_sub_X_cube_mul_mk_count23, mul_one]
      at hmul
    exact hmul
  have hexp : (1 - X' ^ (m + 1)) * (1 - X' ^ (m + 2)) * (1 - X' ^ (m + 3)) =
      1 - X' ^ (m + 1) - X' ^ (m + 2) - X' ^ (m + 3) + X' ^ (2 * m + 3) + X' ^ (2 * m + 4) +
        X' ^ (2 * m + 5) - X' ^ (3 * m + 6) := by
    have h1 := show (1 - X' ^ (m + 1)) * (1 - X' ^ (m + 2)) * (1 - X' ^ (m + 3)) =
        1 - X' ^ (m + 1) - X' ^ (m + 2) - X' ^ (m + 3) + X' ^ (m + 1) * X' ^ (m + 2) +
          X' ^ (m + 1) * X' ^ (m + 3) + X' ^ (m + 2) * X' ^ (m + 3) -
          X' ^ (m + 1) * X' ^ (m + 2) * X' ^ (m + 3) by ring
    rw [h1]; simp_rw [← pow_add]
    rw [show m + 1 + (m + 2) + (m + 3) = 3 * m + 6 by omega,
      show m + 1 + (m + 2) = 2 * m + 3 by omega, show m + 1 + (m + 3) = 2 * m + 4 by omega,
      show m + 2 + (m + 3) = 2 * m + 5 by omega]
  have hcoeff := congrArg (PowerSeries.coeff r) hG
  rw [Polynomial.coeff_coe, coeff_one_sub_X_mul_polyQBinom_eq_plethysmCoeff hr] at hcoeff
  rw [hcoeff, hexp]; dsimp only [X', F]
  simp only [sub_mul, add_mul, one_mul, map_sub, map_add, coeff_X_pow_mul_mk_count23,
    PowerSeries.coeff_mk]
  rw [count23Z_natCast,
    count23Z_of_neg (by omega : (r : ℤ) - ((2 * m + 3 : ℕ) : ℤ) < 0),
    count23Z_of_neg (by omega : (r : ℤ) - ((2 * m + 4 : ℕ) : ℤ) < 0),
    count23Z_of_neg (by omega : (r : ℤ) - ((2 * m + 5 : ℕ) : ℤ) < 0),
    count23Z_of_neg (by omega : (r : ℤ) - ((3 * m + 6 : ℕ) : ℤ) < 0)]
  push_cast
  rw [show (r : ℤ) - ((m : ℤ) + 1) = (r : ℤ) - m - 1 by ring,
    show (r : ℤ) - ((m : ℤ) + 2) = (r : ℤ) - m - 2 by ring,
    show (r : ℤ) - ((m : ℤ) + 3) = (r : ℤ) - m - 3 by ring]; ring

/-- Transposed closed cubic formula ($k = 3$) via Hermite reciprocity. -/
theorem intCast_plethysmCoeff_three_right_twoRowDiagram {m r : ℕ} (hr : 2 * r ≤ 3 * m) :
    (plethysmCoeff m 3 (twoRowDiagram (3 * m - r) r) : ℤ) =
      count23Z r - count23Z ((r : ℤ) - m - 1) - count23Z ((r : ℤ) - m - 2) -
        count23Z ((r : ℤ) - m - 3) := by
  rw [plethysmCoeff_twoRowDiagram_comm, intCast_plethysmCoeff_three_twoRowDiagram hr]

/-- **Stable range ($r \le m$) for cubic plethysm**: $p_{(3m - r, r)}^{3, m} = c_r$. -/
theorem plethysmCoeff_three_twoRowDiagram_of_le {m r : ℕ} (hr : r ≤ m) :
    plethysmCoeff 3 m (twoRowDiagram (3 * m - r) r) = count23 r :=
  Nat.cast_injective (R := ℤ) <| by
    rw [intCast_plethysmCoeff_three_twoRowDiagram (by omega), count23Z_natCast,
      count23Z_of_neg (by omega), count23Z_of_neg (by omega), count23Z_of_neg (by omega)]; ring

/-- In the stable range $r \le m$, $p_{(3m - r, r)}^{3, m}$ counts integers in $[r/3, r/2]$. -/
theorem plethysmCoeff_three_twoRowDiagram_eq_ratIccCount_of_le {m r : ℕ} (hr : r ≤ m) :
    plethysmCoeff 3 m (twoRowDiagram (3 * m - r) r) =
      LatticePolytope.ratIccCount ((r : ℚ) / 3) ((r : ℚ) / 2) := by
  rw [plethysmCoeff_three_twoRowDiagram_of_le hr, count23_eq_ratIccCount_third_half]

end ClosedFormulas

/-! ### Part 6: Concrete Evaluation Witnesses -/

section Witnesses

/-- Concrete vanishing witness: $p_{(7, 5)}^{3, 4} = c_5 - c_0 = 1 - 1 = 0$. -/
theorem plethysmCoeff_three_four_seven_five : plethysmCoeff 3 4 (twoRowDiagram 7 5) = 0 := by
  refine Nat.cast_injective (R := ℤ) ?_
  have h := intCast_plethysmCoeff_three_twoRowDiagram (m := 4) (r := 5) (by decide)
  norm_num [show (5 : ℤ) - 4 - 1 = (0 : ℕ) by rfl, count23Z_natCast] at h; exact h

/-- Transposed vanishing witness via Hermite reciprocity: $p_{(7, 5)}^{4, 3} = 0$. -/
theorem plethysmCoeff_four_three_seven_five : plethysmCoeff 4 3 (twoRowDiagram 7 5) = 0 := by
  rw [plethysmCoeff_twoRowDiagram_comm, plethysmCoeff_three_four_seven_five]

/-- Concrete positive witness: $p_{(6, 6)}^{3, 4} = c_6 - c_1 - c_0 = 2 - 0 - 1 = 1$. -/
theorem plethysmCoeff_three_four_six_six : plethysmCoeff 3 4 (twoRowDiagram 6 6) = 1 := by
  refine Nat.cast_injective (R := ℤ) ?_
  have h := intCast_plethysmCoeff_three_twoRowDiagram (m := 4) (r := 6) (by decide)
  have hc6 : count23 6 = 2 := by rw [show (6 : ℕ) = 0 + 6 by rfl, count23_add_six]; simp
  norm_num [show (6 : ℤ) - 4 - 1 = (1 : ℕ) by rfl, show (6 : ℤ) - 4 - 2 = (0 : ℕ) by rfl,
    count23Z_natCast, hc6] at h; exact h

/-- Concrete positive witness: $p_{(14, 10)}^{3, 8} = c_{10} - c_1 - c_0 = 2 - 0 - 1 = 1$. -/
theorem plethysmCoeff_three_eight_fourteen_ten : plethysmCoeff 3 8 (twoRowDiagram 14 10) = 1 := by
  refine Nat.cast_injective (R := ℤ) ?_
  have h := intCast_plethysmCoeff_three_twoRowDiagram (m := 8) (r := 10) (by decide)
  have hc10 : count23 10 = 2 := by rw [show (10 : ℕ) = 4 + 6 by rfl, count23_add_six]; simp
  norm_num [show (10 : ℤ) - 8 - 1 = (1 : ℕ) by rfl, show (10 : ℤ) - 8 - 2 = (0 : ℕ) by rfl,
    count23Z_natCast, hc10] at h; exact h

/-- Concrete positive witness: $p_{(4, 2)}^{3, 2} = c_2 = 1$. -/
theorem plethysmCoeff_three_two_four_two : plethysmCoeff 3 2 (twoRowDiagram 4 2) = 1 := by
  simpa using plethysmCoeff_three_twoRowDiagram_of_le (m := 2) (r := 2) le_rfl

/-- Concrete positive witness ($d = 2$): $p_{(4, 2)}^{2, 3} = 1$. -/
theorem plethysmCoeff_two_three_four_two : plethysmCoeff 2 3 (twoRowDiagram 4 2) = 1 := by
  simpa using plethysmCoeff_two_left_twoRowDiagram (k := 3) (r := 2) (by decide)

/-- Concrete negative witness ($d = 2$): $p_{(5, 1)}^{2, 3} = 0$. -/
theorem plethysmCoeff_two_three_five_one : plethysmCoeff 2 3 (twoRowDiagram 5 1) = 0 := by
  simpa using plethysmCoeff_two_left_twoRowDiagram (k := 3) (r := 1) (by decide)

end Witnesses

end PaperLib.RepresentationTheory.SymmetricGroup
