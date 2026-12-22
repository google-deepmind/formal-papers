module

public import PaperLib.Combinatorics.ElectricalNetwork.SusceptancePTDF
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Generalized Incidence and Complex Nodal Admittance Matrices

Generalized complex branch--bus incidence matrices with arbitrary sending- and receiving-end tap
weights, nodal shunt augmentation, complete-graph branch indexing, Hermitian-congruence nodal
admittance matrices $Y = A^{\mathrm{H}} \mathrm{diag}(w) A$, and complete-graph entrywise
admittance formulas under standard Lean axioms.

## Main declarations

- `ElectricalNetwork.generalizedIncidenceMatrix`,
  `ElectricalNetwork.generalizedIncidenceMatrix_ones_eq_directedIncidenceMatrix`,
  `ElectricalNetwork.augmentedIncidenceMatrix`: generalized complex branch--bus incidence matrix
  with arbitrary branch tap weights, bridge to `ElectricalNetwork.directedIncidenceMatrix`, and
  nodal shunt augmentation.
- `ElectricalNetwork.OrderedPair`, `ElectricalNetwork.orderedPairEquivFin`,
  `ElectricalNetwork.card_orderedPair`, `ElectricalNetwork.card_orderedPair_add_fin`,
  `ElectricalNetwork.orderedPairAddFinEquivFin`, `ElectricalNetwork.completeGraphIncidence`,
  `ElectricalNetwork.completeAugmentedIncidence`: ordered branch index set and incidence matrices
  for the complete graph $K_n$.
- `ElectricalNetwork.admittanceMatrix`, `ElectricalNetwork.admittanceMatrix_eq_transpose_of_real`,
  `ElectricalNetwork.symBranchWeight`, `ElectricalNetwork.admittanceMatrix_complete_apply_ne`,
  `ElectricalNetwork.admittanceMatrix_complete_apply_self`,
  `ElectricalNetwork.admittanceMatrix_complete_apply_ne_of_symm`,
  `ElectricalNetwork.admittanceMatrix_complete_apply_self_of_symm`: nodal admittance matrix and
  complete-graph diagonal and off-diagonal entry formulas.
- `ElectricalNetwork.twoBus_completeAdmittance_entries`,
  `ElectricalNetwork.singleBranch_tap_admittance_entries`: concrete two-bus complete and
  complex-tap admittance witnesses.

## References

* Samuel Talkington, Daniel Turizo, Sergio A. Dorado-Rojas, Rahul K. Gupta, Daniel K. Molzahn,
  *Differentiating Through Power Flow Solutions for Admittance and Topology Control*,
  arXiv:2510.17071 (2025) (source licensed under CC BY 4.0).
-/

public section

open Matrix

namespace ElectricalNetwork

/-! ### 1. Generalized and Augmented Incidence Matrices -/

section Incidence

variable {V E : Type*} [DecidableEq V]

/-- The generalized branch--bus incidence matrix `A_gen ∈ ℂ^{E × V}` with entry `tapFrom e` at
`fromNode e`, `-tapTo e` at `toNode e`, and `tapFrom e - tapTo e` on self-loops. -/
def generalizedIncidenceMatrix (fromNode toNode : E → V) (tapFrom tapTo : E → ℂ) :
    Matrix E V ℂ :=
  Matrix.of fun e v ↦
    (if v = fromNode e then tapFrom e else 0) - (if v = toNode e then tapTo e else 0)

theorem generalizedIncidenceMatrix_def (fromNode toNode : E → V) (tapFrom tapTo : E → ℂ) :
    generalizedIncidenceMatrix fromNode toNode tapFrom tapTo =
      Matrix.of fun e v ↦
        (if v = fromNode e then tapFrom e else 0) - (if v = toNode e then tapTo e else 0) := by
  rfl

@[simp, grind =]
theorem generalizedIncidenceMatrix_apply (fromNode toNode : E → V) (tapFrom tapTo : E → ℂ)
    (e : E) (v : V) :
    generalizedIncidenceMatrix fromNode toNode tapFrom tapTo e v =
      (if v = fromNode e then tapFrom e else 0) - (if v = toNode e then tapTo e else 0) := by
  rfl

/-- On a self-loop edge, `generalizedIncidenceMatrix` evaluates to `tapFrom e - tapTo e`. -/
theorem generalizedIncidenceMatrix_self_eq (fromNode toNode : E → V) (tapFrom tapTo : E → ℂ)
    {e : E} (hloop : fromNode e = toNode e) :
    generalizedIncidenceMatrix fromNode toNode tapFrom tapTo e (fromNode e) =
      tapFrom e - tapTo e := by simp [hloop]

/-- At the sending bus `fromNode e` of a non-loop edge, `generalizedIncidenceMatrix` equals
`tapFrom e`. -/
theorem generalizedIncidenceMatrix_apply_fromNode (fromNode toNode : E → V)
    (tapFrom tapTo : E → ℂ) {e : E} (hne : fromNode e ≠ toNode e) :
    generalizedIncidenceMatrix fromNode toNode tapFrom tapTo e (fromNode e) = tapFrom e := by
  simp [hne]

/-- At the receiving bus `toNode e` of a non-loop edge, `generalizedIncidenceMatrix` equals
`-tapTo e`. -/
theorem generalizedIncidenceMatrix_apply_toNode (fromNode toNode : E → V)
    (tapFrom tapTo : E → ℂ) {e : E} (hne : fromNode e ≠ toNode e) :
    generalizedIncidenceMatrix fromNode toNode tapFrom tapTo e (toNode e) = -tapTo e := by
  simp [hne.symm]

/-- Outside the endpoints of edge `e`, `generalizedIncidenceMatrix` vanishes. -/
theorem generalizedIncidenceMatrix_apply_of_ne (fromNode toNode : E → V)
    (tapFrom tapTo : E → ℂ) {e : E} {v : V} (hfrom : v ≠ fromNode e) (hto : v ≠ toNode e) :
    generalizedIncidenceMatrix fromNode toNode tapFrom tapTo e v = 0 := by simp [hfrom, hto]

/-- With unit tap weights `tapFrom = 1` and `tapTo = 1`, `generalizedIncidenceMatrix` agrees with
the transpose of `directedIncidenceMatrix toNode fromNode` embedded in `ℂ`. -/
theorem generalizedIncidenceMatrix_ones_eq_directedIncidenceMatrix (fromNode toNode : E → V) :
    generalizedIncidenceMatrix fromNode toNode 1 1 =
      ((directedIncidenceMatrix toNode fromNode).map Complex.ofReal)ᵀ := by
  ext e v
  simp only [generalizedIncidenceMatrix_apply, Pi.one_apply, Matrix.transpose_apply,
    Matrix.map_apply, directedIncidenceMatrix_apply]
  split_ifs <;> simp

/-- Transpose form of `generalizedIncidenceMatrix_ones_eq_directedIncidenceMatrix`. -/
theorem generalizedIncidenceMatrix_transpose_ones_eq_directedIncidenceMatrix
    (fromNode toNode : E → V) :
    (generalizedIncidenceMatrix fromNode toNode 1 1)ᵀ =
      (directedIncidenceMatrix toNode fromNode).map Complex.ofReal := by
  rw [generalizedIncidenceMatrix_ones_eq_directedIncidenceMatrix, Matrix.transpose_transpose]

/-- The augmented branch-and-shunt incidence matrix `A ∈ ℂ^{(E ⊕ V) × V}` obtained by stacking
`generalizedIncidenceMatrix fromNode toNode tapFrom tapTo` above the `V × V` identity matrix. -/
def augmentedIncidenceMatrix (fromNode toNode : E → V) (tapFrom tapTo : E → ℂ) :
    Matrix (E ⊕ V) V ℂ :=
  Matrix.of
    (Sum.elim (generalizedIncidenceMatrix fromNode toNode tapFrom tapTo) (1 : Matrix V V ℂ))

theorem augmentedIncidenceMatrix_def (fromNode toNode : E → V) (tapFrom tapTo : E → ℂ) :
    augmentedIncidenceMatrix fromNode toNode tapFrom tapTo =
      Matrix.of
        (Sum.elim (generalizedIncidenceMatrix fromNode toNode tapFrom tapTo)
          (1 : Matrix V V ℂ)) := by rfl

@[simp, grind =]
theorem augmentedIncidenceMatrix_apply (fromNode toNode : E → V) (tapFrom tapTo : E → ℂ)
    (r : E ⊕ V) (v : V) :
    augmentedIncidenceMatrix fromNode toNode tapFrom tapTo r v =
      Sum.elim (fun e w ↦ generalizedIncidenceMatrix fromNode toNode tapFrom tapTo e w)
        (fun u w ↦ if u = w then (1 : ℂ) else 0) r v := by
  rcases r with e | u
  · rfl
  · change (1 : Matrix V V ℂ) u v = if u = v then 1 else 0
    rw [Matrix.one_apply]

/-- Branch-row evaluation of `augmentedIncidenceMatrix`. -/
theorem augmentedIncidenceMatrix_apply_inl (fromNode toNode : E → V) (tapFrom tapTo : E → ℂ)
    (e : E) (v : V) :
    augmentedIncidenceMatrix fromNode toNode tapFrom tapTo (Sum.inl e) v =
      generalizedIncidenceMatrix fromNode toNode tapFrom tapTo e v := by
  simp

/-- Nodal shunt-row evaluation of `augmentedIncidenceMatrix`. -/
theorem augmentedIncidenceMatrix_apply_inr (fromNode toNode : E → V) (tapFrom tapTo : E → ℂ)
    (u v : V) :
    augmentedIncidenceMatrix fromNode toNode tapFrom tapTo (Sum.inr u) v =
      if u = v then (1 : ℂ) else 0 := by simp

end Incidence

/-! ### 2. Complete-Graph Branch Indexing and Incidence Matrices -/

section CompleteGraph

/-- Ordered branch index set `{(i, j) ∈ Fin n × Fin n | i < j}` of the complete graph `K_n`. -/
abbrev OrderedPair (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

private lemma pos_of_fin_choose_two {n : ℕ} (k : Fin (n.choose 2)) : 0 < n :=
  Nat.pos_of_ne_zero fun hn ↦ by
    subst hn
    exact Nat.not_lt_zero k.val (by simpa using k.isLt)

private def maxChooseIdx (n k : ℕ) (hn : 0 < n) : ℕ :=
  ((Finset.range n).filter (fun j ↦ j.choose 2 ≤ k)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, Nat.zero_le _⟩⟩

private lemma maxChooseIdx_mem {n k : ℕ} (hn : 0 < n) :
    maxChooseIdx n k hn ∈ (Finset.range n).filter (fun j ↦ j.choose 2 ≤ k) :=
  Finset.max'_mem _ _

private lemma maxChooseIdx_lt {n k : ℕ} (hn : 0 < n) : maxChooseIdx n k hn < n :=
  Finset.mem_range.mp (Finset.mem_filter.mp (maxChooseIdx_mem hn)).1

private lemma maxChooseIdx_choose_le {n k : ℕ} (hn : 0 < n) :
    (maxChooseIdx n k hn).choose 2 ≤ k :=
  (Finset.mem_filter.mp (maxChooseIdx_mem hn)).2

private lemma sub_lt_maxChooseIdx {n : ℕ} (k : Fin (n.choose 2)) :
    let hn := pos_of_fin_choose_two k
    k.val - (maxChooseIdx n k.val hn).choose 2 < maxChooseIdx n k.val hn := by
  intro hn
  set j := maxChooseIdx n k.val hn
  have hj_le : j.choose 2 ≤ k.val := maxChooseIdx_choose_le hn
  by_contra hnot
  have hj_le_sub : j ≤ k.val - j.choose 2 := not_lt.mp hnot
  have hsucc : (j + 1).choose 2 = j.choose 2 + j := by
    simpa [add_comm] using Nat.choose_succ_succ j 1
  have hsucc_le : (j + 1).choose 2 ≤ k.val := by omega
  have hj1_lt : j + 1 < n := by
    by_contra hj1_ge
    have hn_le : n.choose 2 ≤ k.val := le_trans (Nat.choose_le_choose 2 (not_lt.mp hj1_ge)) hsucc_le
    exact absurd hn_le (not_le_of_gt k.isLt)
  have hle_max : j + 1 ≤ j := Finset.le_max' _ (j + 1)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj1_lt, hsucc_le⟩)
  omega

private lemma maxChooseIdx_eq {n i j : ℕ} (hj : j < n) (hij : i < j) (hn : 0 < n) :
    maxChooseIdx n (j.choose 2 + i) hn = j := by
  have hj_mem : j ∈ (Finset.range n).filter (fun j' ↦ j'.choose 2 ≤ j.choose 2 + i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, Nat.le_add_right _ _⟩
  refine le_antisymm (Finset.max'_le _ _ _ fun j' hj' ↦ ?_) (Finset.le_max' _ j hj_mem)
  have hj'_le : j'.choose 2 ≤ j.choose 2 + i := (Finset.mem_filter.mp hj').2
  by_contra hgt
  have hch1 : (j + 1).choose 2 ≤ j'.choose 2 := Nat.choose_le_choose 2 (not_le.mp hgt)
  have hsucc : (j + 1).choose 2 = j.choose 2 + j := by
    simpa [add_comm] using Nat.choose_succ_succ j 1
  omega

/-- Explicit triangular-number equivalence between ordered branch pairs `OrderedPair n` and
`Fin (n.choose 2)`, mapping `(i, j)` (`i < j`) to `j.choose 2 + i`. -/
def orderedPairEquivFin (n : ℕ) : OrderedPair n ≃ Fin (n.choose 2) where
  toFun p := ⟨p.val.2.val.choose 2 + p.val.1.val, by
    have hij : p.val.1.val < p.val.2.val := p.property
    have hsucc : (p.val.2.val + 1).choose 2 = p.val.2.val.choose 2 + p.val.2.val := by
      simpa [add_comm] using Nat.choose_succ_succ p.val.2.val 1
    have hle : (p.val.2.val + 1).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 p.val.2.isLt
    omega⟩
  invFun k :=
    let hn := pos_of_fin_choose_two k
    let j := maxChooseIdx n k.val hn
    have hij := sub_lt_maxChooseIdx k
    ⟨(⟨k.val - j.choose 2, lt_trans hij (maxChooseIdx_lt hn)⟩, ⟨j, maxChooseIdx_lt hn⟩), hij⟩
  left_inv p := by
    rcases p with ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hij⟩
    change i < j at hij
    apply Subtype.ext; apply Prod.ext
    · apply Fin.ext
      dsimp only
      rw [maxChooseIdx_eq hj hij]
      exact Nat.add_sub_cancel_left _ _
    · apply Fin.ext
      dsimp only
      exact maxChooseIdx_eq hj hij _
  right_inv k := by
    apply Fin.ext
    dsimp only
    exact Nat.add_sub_cancel' (maxChooseIdx_choose_le (pos_of_fin_choose_two k))

@[simp]
theorem orderedPairEquivFin_apply (n : ℕ) (p : OrderedPair n) :
    (orderedPairEquivFin n p).val = p.val.2.val.choose 2 + p.val.1.val := by rfl

/-- The number of ordered pairs `(i, j)` in `Fin n` with `i < j` equals `n.choose 2`. -/
theorem card_orderedPair (n : ℕ) : Fintype.card (OrderedPair n) = n.choose 2 := by
  simpa using Fintype.card_congr (orderedPairEquivFin n)

private lemma choose_two_add_self (n : ℕ) : n.choose 2 + n = n * (n + 1) / 2 := by
  rw [Nat.choose_two_right, ← Nat.add_mul_div_left (n * (n - 1)) n (by norm_num)]
  congr 1
  rcases n with _ | k
  · simp
  · simp only [Nat.add_one_sub_one]; ring

/-- The augmented complete-graph index set `OrderedPair n ⊕ Fin n` has cardinality
`n * (n + 1) / 2`. -/
theorem card_orderedPair_add_fin (n : ℕ) :
    Fintype.card (OrderedPair n ⊕ Fin n) = n * (n + 1) / 2 := by
  rw [Fintype.card_sum, card_orderedPair, Fintype.card_fin, choose_two_add_self]

/-- Explicit equivalence between `OrderedPair n ⊕ Fin n` and `Fin (n * (n + 1) / 2)`. -/
def orderedPairAddFinEquivFin (n : ℕ) : (OrderedPair n ⊕ Fin n) ≃ Fin (n * (n + 1) / 2) :=
  ((orderedPairEquivFin n).sumCongr (Equiv.refl (Fin n))).trans
    (finSumFinEquiv.trans (finCongr (by
      rw [Nat.choose_two_right, ← Nat.add_mul_div_left (n * (n - 1)) n (by norm_num)]
      congr 1
      rcases n with _ | k
      · simp
      · simp only [Nat.add_one_sub_one]; ring)))

@[simp]
theorem orderedPairAddFinEquivFin_apply_inl (n : ℕ) (p : OrderedPair n) :
    (orderedPairAddFinEquivFin n (Sum.inl p)).val = p.val.2.val.choose 2 + p.val.1.val := by rfl

@[simp]
theorem orderedPairAddFinEquivFin_apply_inr (n : ℕ) (i : Fin n) :
    (orderedPairAddFinEquivFin n (Sum.inr i)).val = n.choose 2 + i.val := by rfl

/-- The branch--bus incidence matrix of the complete graph `K_n` on `Fin n` with unit tap weights
and ordered branch index set `OrderedPair n`. -/
def completeGraphIncidence (n : ℕ) : Matrix (OrderedPair n) (Fin n) ℂ :=
  generalizedIncidenceMatrix (fun e : OrderedPair n ↦ e.val.1) (fun e : OrderedPair n ↦ e.val.2) 1 1

theorem completeGraphIncidence_def (n : ℕ) :
    completeGraphIncidence n =
      generalizedIncidenceMatrix
        (fun e : OrderedPair n ↦ e.val.1) (fun e : OrderedPair n ↦ e.val.2) 1 1 := by rfl

@[simp, grind =]
theorem completeGraphIncidence_apply (n : ℕ) (e : OrderedPair n) (v : Fin n) :
    completeGraphIncidence n e v =
      (if v = e.val.1 then (1 : ℂ) else 0) - (if v = e.val.2 then 1 else 0) := by
  rw [completeGraphIncidence_def, generalizedIncidenceMatrix_apply]
  rfl

/-- The augmented branch-and-shunt incidence matrix of the complete graph `K_n` on `Fin n` with
unit tap weights. -/
def completeAugmentedIncidence (n : ℕ) : Matrix (OrderedPair n ⊕ Fin n) (Fin n) ℂ :=
  augmentedIncidenceMatrix (fun e : OrderedPair n ↦ e.val.1) (fun e : OrderedPair n ↦ e.val.2) 1 1

theorem completeAugmentedIncidence_def (n : ℕ) :
    completeAugmentedIncidence n =
      augmentedIncidenceMatrix
        (fun e : OrderedPair n ↦ e.val.1) (fun e : OrderedPair n ↦ e.val.2) 1 1 := by rfl

@[simp, grind =]
theorem completeAugmentedIncidence_apply (n : ℕ) (r : OrderedPair n ⊕ Fin n) (v : Fin n) :
    completeAugmentedIncidence n r v =
      Sum.elim (fun e w ↦ completeGraphIncidence n e w)
        (fun u w ↦ if u = w then (1 : ℂ) else 0) r v := by
  rw [completeAugmentedIncidence_def, augmentedIncidenceMatrix_apply]
  rcases r with e | u
  · simp
  · rfl

end CompleteGraph

/-! ### 3. Nodal Admittance Matrix and Complete-Graph Entry Formulas -/

section Admittance

/-- The nodal admittance matrix `Y(A, w) = Aᴴ * diag(w) * A ∈ ℂ^{V × V}` associated with incidence
matrix `A ∈ ℂ^{R × V}` and branch/shunt admittance weights `w : R → ℂ`. -/
def admittanceMatrix {V R : Type*} [Fintype R] [DecidableEq R] (A : Matrix R V ℂ) (w : R → ℂ) :
    Matrix V V ℂ :=
  Aᴴ * Matrix.diagonal w * A

theorem admittanceMatrix_def {V R : Type*} [Fintype R] [DecidableEq R]
    (A : Matrix R V ℂ) (w : R → ℂ) :
    admittanceMatrix A w = Aᴴ * Matrix.diagonal w * A := by rfl

@[simp, grind =]
theorem admittanceMatrix_apply {V R : Type*} [Fintype R] [DecidableEq R]
    (A : Matrix R V ℂ) (w : R → ℂ) (i j : V) :
    admittanceMatrix A w i j = ∑ r : R, star (A r i) * w r * A r j := by
  rw [admittanceMatrix_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]

/-- When `A` has purely real entries, `admittanceMatrix A w` equals `Aᵀ * diag(w) * A`. -/
theorem admittanceMatrix_eq_transpose_of_real {V R : Type*} [Fintype R] [DecidableEq R]
    (A : Matrix R V ℂ) (w : R → ℂ) (hA : ∀ r v, (A r v).im = 0) :
    admittanceMatrix A w = Aᵀ * Matrix.diagonal w * A := by
  have hH : Aᴴ = Aᵀ := by
    ext v r
    rw [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    exact Complex.conj_eq_iff_im.mpr (hA r v)
  rw [admittanceMatrix_def, hH]

/-- Symmetric extension of branch admittances `w_br : OrderedPair n → ℂ` to `Fin n × Fin n`,
setting `w_{ji} := w_{ij}` for `i < j` and `0` on the diagonal. -/
def symBranchWeight {n : ℕ} (w_br : OrderedPair n → ℂ) (i j : Fin n) : ℂ :=
  if h : i < j then w_br ⟨(i, j), h⟩
  else if h' : j < i then w_br ⟨(j, i), h'⟩
  else 0

theorem symBranchWeight_def {n : ℕ} (w_br : OrderedPair n → ℂ) :
    symBranchWeight w_br = fun i j ↦
      if h : i < j then w_br ⟨(i, j), h⟩
      else if h' : j < i then w_br ⟨(j, i), h'⟩
      else 0 := by rfl

@[simp, grind =]
theorem symBranchWeight_apply {n : ℕ} (w_br : OrderedPair n → ℂ) (i j : Fin n) :
    symBranchWeight w_br i j =
      if h : i < j then w_br ⟨(i, j), h⟩
      else if h' : j < i then w_br ⟨(j, i), h'⟩
      else 0 := by rfl

/-- `symBranchWeight w_br` is symmetric in its two bus arguments. -/
theorem symBranchWeight_symm {n : ℕ} (w_br : OrderedPair n → ℂ) (i j : Fin n) :
    symBranchWeight w_br i j = symBranchWeight w_br j i := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, not_lt_of_gt hij]
  · simp
  · simp [hji, not_lt_of_gt hji]

private lemma star_completeGraphIncidence_apply (n : ℕ) (e : OrderedPair n) (i : Fin n) :
    star (completeGraphIncidence n e i) = completeGraphIncidence n e i := by
  rw [completeGraphIncidence_apply]
  split_ifs <;> simp

private lemma completeGraphIncidence_mul_ne {n : ℕ} (e : OrderedPair n) {i j : Fin n}
    (hij : i ≠ j) :
    completeGraphIncidence n e i * completeGraphIncidence n e j =
      if (e.val.1 = i ∧ e.val.2 = j) ∨ (e.val.1 = j ∧ e.val.2 = i) then -1 else 0 := by
  rcases e with ⟨⟨a, b⟩, hab⟩
  change a < b at hab
  have hab_ne : a ≠ b := ne_of_lt hab
  simp only [completeGraphIncidence_apply]
  by_cases ha_i : i = a <;> by_cases hb_i : i = b <;>
    by_cases ha_j : j = a <;> by_cases hb_j : j = b <;> simp_all [eq_comm]

private lemma orderedPair_pair_eq_iff {n : ℕ} {i j : Fin n} (hij : i < j) (e : OrderedPair n) :
    ((e.val.1 = i ∧ e.val.2 = j) ∨ (e.val.1 = j ∧ e.val.2 = i)) ↔ e = ⟨(i, j), hij⟩ := by
  rcases e with ⟨⟨a, b⟩, hab⟩
  change a < b at hab
  refine ⟨?_, fun heq ↦ ?_⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact absurd (lt_trans hij hab) (lt_irrefl _)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Subtype.ext_iff.mp heq)
    exact Or.inl ⟨rfl, rfl⟩

private lemma complete_shunt_sum (n : ℕ) (w_br : OrderedPair n → ℂ) (w_sh : Fin n → ℂ)
    (i j : Fin n) :
    ∑ u : Fin n, star (completeAugmentedIncidence n (Sum.inr u) i) *
      Sum.elim w_br w_sh (Sum.inr u) * completeAugmentedIncidence n (Sum.inr u) j =
      if i = j then w_sh i else 0 := by
  by_cases hij : i = j
  · subst hij; simp [completeAugmentedIncidence_apply]
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    simp only [completeAugmentedIncidence_apply, Sum.elim_inr]
    split_ifs with hui huj
    · exact absurd (hui.symm.trans huj) hij
    · simp
    · simp
    · simp

/-- Off-diagonal entry `Y_{ij} = -w^{br}_{ij}` (`i ≠ j`) of the complete-graph nodal admittance
matrix. -/
theorem admittanceMatrix_complete_apply_ne {n : ℕ} (w_br : OrderedPair n → ℂ) (w_sh : Fin n → ℂ)
    {i j : Fin n} (hij : i ≠ j) :
    admittanceMatrix (completeAugmentedIncidence n) (Sum.elim w_br w_sh) i j =
      -symBranchWeight w_br i j := by
  rw [admittanceMatrix_apply, Fintype.sum_sum_type, complete_shunt_sum]
  simp only [hij, ↓reduceIte, add_zero]
  have hbr : ∑ e : OrderedPair n,
      star (completeAugmentedIncidence n (Sum.inl e) i) * Sum.elim w_br w_sh (Sum.inl e) *
        completeAugmentedIncidence n (Sum.inl e) j =
      ∑ e : OrderedPair n,
        (if (e.val.1 = i ∧ e.val.2 = j) ∨ (e.val.1 = j ∧ e.val.2 = i) then -w_br e else 0) := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [completeAugmentedIncidence_apply, Sum.elim_inl, star_completeGraphIncidence_apply]
    rw [mul_right_comm, completeGraphIncidence_mul_ne e hij]
    split_ifs <;> ring
  rw [hbr]
  rcases lt_trichotomy i j with hij_lt | rfl | hji_lt
  · simp only [orderedPair_pair_eq_iff hij_lt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      symBranchWeight_apply, hij_lt, ↓reduceDIte]
  · exact absurd rfl hij
  · have hsym : ∀ e : OrderedPair n,
        ((e.val.1 = i ∧ e.val.2 = j) ∨ (e.val.1 = j ∧ e.val.2 = i)) ↔ e = ⟨(j, i), hji_lt⟩ :=
      fun e ↦ or_comm.trans (orderedPair_pair_eq_iff hji_lt e)
    simp only [hsym, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, symBranchWeight_apply,
      not_lt_of_gt hji_lt, hji_lt, ↓reduceDIte]

private lemma completeGraphIncidence_sq {n : ℕ} (e : OrderedPair n) (i : Fin n) :
    completeGraphIncidence n e i * completeGraphIncidence n e i =
      if e.val.1 = i ∨ e.val.2 = i then 1 else 0 := by
  rcases e with ⟨⟨a, b⟩, hab⟩
  change a < b at hab
  have hab_ne : a ≠ b := ne_of_lt hab
  simp only [completeGraphIncidence_apply]
  by_cases ha : i = a <;> by_cases hb : i = b <;> simp_all [eq_comm]

/-- Diagonal entry `Y_{ii} = w^{sh}_i + ∑_{j ≠ i} w^{br}_{ij}` of the complete-graph nodal
admittance matrix. -/
theorem admittanceMatrix_complete_apply_self {n : ℕ} (w_br : OrderedPair n → ℂ) (w_sh : Fin n → ℂ)
    (i : Fin n) :
    admittanceMatrix (completeAugmentedIncidence n) (Sum.elim w_br w_sh) i i =
      w_sh i + ∑ j ∈ Finset.univ.erase i, symBranchWeight w_br i j := by
  rw [admittanceMatrix_apply, Fintype.sum_sum_type, add_comm, complete_shunt_sum]
  simp only [↓reduceIte]
  congr 1
  have hbr : ∑ e : OrderedPair n,
      star (completeAugmentedIncidence n (Sum.inl e) i) * Sum.elim w_br w_sh (Sum.inl e) *
        completeAugmentedIncidence n (Sum.inl e) i =
      ∑ e ∈ Finset.univ.filter (fun e : OrderedPair n ↦ e.val.1 = i ∨ e.val.2 = i), w_br e := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [completeAugmentedIncidence_apply, Sum.elim_inl, star_completeGraphIncidence_apply]
    rw [mul_right_comm, completeGraphIncidence_sq e i]
    split_ifs <;> ring
  rw [hbr]
  refine (Finset.sum_bij
    (fun j (hj : j ∈ Finset.univ.erase i) ↦
      if h : i < j then ⟨(i, j), h⟩
      else ⟨(j, i), lt_of_le_of_ne (not_lt.mp h) (Finset.mem_erase.mp hj).1⟩)
    ?_ ?_ ?_ ?_).symm
  · intro j _; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; split_ifs <;> simp
  · intro j₁ hj₁ j₂ hj₂ heq
    have hj₁_ne : j₁ ≠ i := (Finset.mem_erase.mp hj₁).1
    have hj₂_ne : j₂ ≠ i := (Finset.mem_erase.mp hj₂).1
    split_ifs at heq with h₁ h₂
    · exact (Prod.ext_iff.mp (Subtype.ext_iff.mp heq)).2
    · exact absurd (Prod.ext_iff.mp (Subtype.ext_iff.mp heq)).1 hj₂_ne.symm
    · exact absurd (Prod.ext_iff.mp (Subtype.ext_iff.mp heq)).1 hj₁_ne
    · exact (Prod.ext_iff.mp (Subtype.ext_iff.mp heq)).1
  · intro e he
    rw [Finset.mem_filter] at he; rcases e with ⟨⟨a, b⟩, hab⟩
    rcases he.2 with rfl | rfl
    · exact ⟨b, Finset.mem_erase.mpr ⟨ne_of_gt hab, Finset.mem_univ _⟩, by simp [hab]⟩
    · exact ⟨a, Finset.mem_erase.mpr ⟨ne_of_lt hab, Finset.mem_univ _⟩, by simp [not_lt_of_gt hab]⟩
  · intro j hj
    have hj_ne : j ≠ i := (Finset.mem_erase.mp hj).1
    split_ifs with h
    · simp [symBranchWeight_apply, h]
    · have hji : j < i := lt_of_le_of_ne (not_lt.mp h) hj_ne
      simp [symBranchWeight_apply, h, hji]

/-- Off-diagonal complete-graph admittance formula for a symmetric matrix of branch weights. -/
theorem admittanceMatrix_complete_apply_ne_of_symm {n : ℕ} (w_br : Fin n → Fin n → ℂ)
    (hw : ∀ a b, w_br a b = w_br b a) (w_sh : Fin n → ℂ) {i j : Fin n} (hij : i ≠ j) :
    admittanceMatrix (completeAugmentedIncidence n)
        (Sum.elim (fun e : OrderedPair n ↦ w_br e.val.1 e.val.2) w_sh) i j =
      -w_br i j := by
  rw [admittanceMatrix_complete_apply_ne _ w_sh hij]
  congr 1
  rcases lt_trichotomy i j with h | rfl | h
  · simp [symBranchWeight_apply, h]
  · exact absurd rfl hij
  · simp [symBranchWeight_apply, not_lt_of_gt h, h, hw i j]

/-- Diagonal complete-graph admittance formula for a symmetric matrix of branch weights. -/
theorem admittanceMatrix_complete_apply_self_of_symm {n : ℕ} (w_br : Fin n → Fin n → ℂ)
    (hw : ∀ a b, w_br a b = w_br b a) (w_sh : Fin n → ℂ) (i : Fin n) :
    admittanceMatrix (completeAugmentedIncidence n)
        (Sum.elim (fun e : OrderedPair n ↦ w_br e.val.1 e.val.2) w_sh) i i =
      w_sh i + ∑ j ∈ Finset.univ.erase i, w_br i j := by
  rw [admittanceMatrix_complete_apply_self]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_ne : j ≠ i := (Finset.mem_erase.mp hj).1
  rcases lt_trichotomy i j with h | rfl | h
  · simp [symBranchWeight_apply, h]
  · exact absurd rfl hj_ne
  · simp [symBranchWeight_apply, not_lt_of_gt h, h, hw i j]

end Admittance

/-! ### 4. Concrete Two-Bus Witnesses -/

section Witnesses

/-- Concrete two-bus complete-graph admittance witness verifying all four nodal admittance
entries and cardinality `3`. -/
theorem twoBus_completeAdmittance_entries (w_br : OrderedPair 2 → ℂ) (w_sh : Fin 2 → ℂ) :
    let e₀₁ : OrderedPair 2 := ⟨(0, 1), by decide⟩
    let Y := admittanceMatrix (completeAugmentedIncidence 2) (Sum.elim w_br w_sh)
    Fintype.card (OrderedPair 2 ⊕ Fin 2) = 3 ∧
      Y 0 0 = w_sh 0 + w_br e₀₁ ∧ Y 0 1 = -w_br e₀₁ ∧
      Y 1 0 = -w_br e₀₁ ∧ Y 1 1 = w_sh 1 + w_br e₀₁ := by
  intro e₀₁ Y
  have herase0 : Finset.univ.erase (0 : Fin 2) = {1} := by ext j; fin_cases j <;> simp
  have herase1 : Finset.univ.erase (1 : Fin 2) = {0} := by ext j; fin_cases j <;> simp
  have h01 : (0 : Fin 2) < 1 := by decide
  refine ⟨card_orderedPair_add_fin 2, ?_, ?_, ?_, ?_⟩
  · dsimp only [Y]; rw [admittanceMatrix_complete_apply_self, herase0]; simp [h01, e₀₁]
  · dsimp only [Y]; rw [admittanceMatrix_complete_apply_ne _ _ (by decide)]; simp [h01, e₀₁]
  · dsimp only [Y]
    rw [admittanceMatrix_complete_apply_ne _ _ (by decide)]
    simp [not_lt_of_gt h01, e₀₁]
  · dsimp only [Y]
    rw [admittanceMatrix_complete_apply_self, herase1]
    simp [not_lt_of_gt h01, e₀₁]

/-- Concrete single-branch complex-tap admittance witness on two buses, exhibiting Hermitian
conjugate off-diagonal entries `-star τ * w_line` and `-τ * w_line`. -/
theorem singleBranch_tap_admittance_entries (τ w_line : ℂ) :
    let A := generalizedIncidenceMatrix (fun _ : Fin 1 ↦ (0 : Fin 2))
      (fun _ : Fin 1 ↦ (1 : Fin 2)) (fun _ ↦ τ) (fun _ ↦ 1)
    let Y := admittanceMatrix A (fun _ ↦ w_line)
    Y 0 0 = star τ * w_line * τ ∧ Y 0 1 = -star τ * w_line ∧
      Y 1 0 = -w_line * τ ∧ Y 1 1 = w_line := by
  intro A Y
  have hY : ∀ i j, Y i j = star (A 0 i) * w_line * A 0 j := fun i j ↦ by
    dsimp only [Y]; rw [admittanceMatrix_apply, Fintype.sum_unique]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hY]; simp [A]
  · rw [hY]; simp [A]
  · rw [hY]; simp [A]
  · rw [hY]; simp [A]

end Witnesses

end ElectricalNetwork
