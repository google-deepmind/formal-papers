module

public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.Combinatorics.Young.RimHook

import Mathlib.Algebra.Module.BigOperators

/-!
# Fermionic Fock Space, Maya States, and Boson–Fermion Rim-Hook Action

This module develops the combinatorial Maya-state realization of the semi-infinite wedge
(fermionic Fock) space over a commutative ring, the charge-zero bijection with Young diagrams and
rim hooks, the canonical anticommutation relations (CAR), normal-ordered fermionic current modes,
the Murnaghan–Nakayama rim-hook action identity, and the Heisenberg commutator relations.

## Main declarations

* `LaurentSeries.MayaState`, `LaurentSeries.mayaBound`, `LaurentSeries.mayaOccWindow`
* `LaurentSeries.mayaOfYoungDiagram`, `LaurentSeries.youngDiagramOfChargeZeroMaya`,
  `LaurentSeries.youngDiagramEquivChargeZeroMaya`
* `LaurentSeries.mayaOfYoungDiagram_of_isRimHook`, `LaurentSeries.exists_isRimHook_of_maya_hop`,
  `LaurentSeries.rimHookMayaHopEquiv`, `LaurentSeries.rimHookMayaHopEquiv_fermion_sign`
* `LaurentSeries.FermionFock`, `LaurentSeries.fermBasis`, `LaurentSeries.fermVacuum`,
  `LaurentSeries.fermCreate`, `LaurentSeries.fermAnnih`
* `LaurentSeries.fermCreate_mul_fermCreate_add`, `LaurentSeries.fermCreate_sq`,
  `LaurentSeries.fermAnnih_mul_fermAnnih_add`, `LaurentSeries.fermAnnih_sq`,
  `LaurentSeries.fermCreate_mul_fermAnnih_add`
* `LaurentSeries.fermNormalPair`, `LaurentSeries.fermJ`,
  `LaurentSeries.fermJ_neg_mayaOfYoungDiagram`, `LaurentSeries.lie_fermJ`

## References

* Alexander Alexandrov, Saswati Dhara, *On higher Brézin-Gross-Witten tau-functions*,
  arXiv:2204.12273 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace LaurentSeries

/-- A Maya state encoding a semi-infinite subset of $\mathbb{Z}$ by its finite set of negative
occupied sites (`neg`) and its finite set of nonnegative unoccupied sites (`holes`). -/
@[ext]
structure MayaState where
  /-- Occupied sites strictly below $0$. -/
  neg : Finset ℤ
  /-- Unoccupied sites greater than or equal to $0$. -/
  holes : Finset ℤ
  /-- Every element of `neg` is strictly negative. -/
  neg_lt : ∀ x ∈ neg, x < 0
  /-- Every element of `holes` is nonnegative. -/
  holes_nonneg : ∀ x ∈ holes, 0 ≤ x
deriving DecidableEq

namespace MayaState

/-- The Dirac-sea vacuum Maya state with no negative particles and no nonnegative holes. -/
def vacuum : MayaState := ⟨∅, ∅, by simp, by simp⟩

/-- Definitional unfolding of `MayaState.vacuum`. -/
lemma vacuum_def : vacuum = ⟨∅, ∅, by simp, by simp⟩ := rfl

@[simp, grind =] lemma vacuum_neg : vacuum.neg = ∅ := rfl

@[simp, grind =] lemma vacuum_holes : vacuum.holes = ∅ := rfl

/-- Default `Inhabited` instance on `MayaState` given by `MayaState.vacuum`. -/
instance instInhabited : Inhabited MayaState := ⟨vacuum⟩

/-- Site occupation boolean of `S` at `n : ℤ`: `true` on `S.neg` for `n < 0` and outside `S.holes`
for `0 ≤ n`. -/
def occ (S : MayaState) (n : ℤ) : Bool :=
  if n < 0 then decide (n ∈ S.neg) else decide (n ∉ S.holes)

/-- Definitional unfolding of `MayaState.occ`. -/
lemma occ_def (S : MayaState) (n : ℤ) :
    S.occ n = if n < 0 then decide (n ∈ S.neg) else decide (n ∉ S.holes) := rfl

/-- Characterization of `S.occ n = true`. -/
@[simp, grind =]
lemma occ_iff (S : MayaState) (n : ℤ) :
    S.occ n = true ↔ (n < 0 ∧ n ∈ S.neg) ∨ (0 ≤ n ∧ n ∉ S.holes) := by
  rw [occ_def]
  split_ifs with h
  · simp [h, not_le.mpr h]
  · have h0 : 0 ≤ n := not_lt.mp h
    simp [h, h0]

/-- Characterization of `S.occ n = false`. -/
@[simp, grind =]
lemma occ_eq_false_iff (S : MayaState) (n : ℤ) :
    S.occ n = false ↔ (n < 0 ∧ n ∉ S.neg) ∨ (0 ≤ n ∧ n ∈ S.holes) := by
  rw [occ_def]
  split_ifs with h
  · simp [h, not_le.mpr h]
  · have h0 : 0 ≤ n := not_lt.mp h
    simp [h, h0]

lemma occ_of_lt_zero (S : MayaState) {n : ℤ} (hn : n < 0) :
    S.occ n = decide (n ∈ S.neg) := ite_eq_left hn

lemma occ_of_nonneg (S : MayaState) {n : ℤ} (hn : 0 ≤ n) :
    S.occ n = decide (n ∉ S.holes) := ite_eq_right (not_lt.mpr hn)

@[simp, grind =]
lemma vacuum_occ (n : ℤ) : vacuum.occ n = decide (0 ≤ n) := by
  rw [occ_def]
  split_ifs with h
  · simp [not_le.mpr h]
  · simp [not_lt.mp h]

/-- Extensionality of Maya states by their site-occupation function `occ`. -/
lemma ext_occ {S₁ S₂ : MayaState} (h : ∀ n, S₁.occ n = S₂.occ n) : S₁ = S₂ := by
  have hneg {A B : MayaState} (hAB : ∀ n, A.occ n = B.occ n) {x : ℤ} (hx : x ∈ A.neg) :
      x ∈ B.neg := by
    simpa [occ_of_lt_zero _ (A.neg_lt x hx), hx] using (hAB x).symm
  have hholes {A B : MayaState} (hAB : ∀ n, A.occ n = B.occ n) {x : ℤ} (hx : x ∈ A.holes) :
      x ∈ B.holes := by
    simpa [occ_of_nonneg _ (A.holes_nonneg x hx), hx] using (hAB x).symm
  exact MayaState.ext (Finset.ext fun _ ↦ ⟨hneg h, hneg fun n ↦ (h n).symm⟩)
    (Finset.ext fun _ ↦ ⟨hholes h, hholes fun n ↦ (h n).symm⟩)

/-- Fermionic charge `#S.neg - #S.holes` of a Maya state `S`. -/
def charge (S : MayaState) : ℤ := (S.neg.card : ℤ) - (S.holes.card : ℤ)

/-- Definitional unfolding of `MayaState.charge`. -/
lemma charge_def (S : MayaState) : S.charge = (S.neg.card : ℤ) - (S.holes.card : ℤ) := rfl

@[simp, grind =] lemma vacuum_charge : vacuum.charge = 0 := by simp [charge_def]

/-- Number of occupied sites of `S` strictly less than `n`. -/
def countLt (S : MayaState) (n : ℤ) : ℕ :=
  (S.neg.filter (· < n)).card + (if 0 < n then (Finset.Ico 0 n \ S.holes).card else 0)

/-- Definitional unfolding of `MayaState.countLt`. -/
lemma countLt_def (S : MayaState) (n : ℤ) :
    S.countLt n =
      (S.neg.filter (· < n)).card + (if 0 < n then (Finset.Ico 0 n \ S.holes).card else 0) := rfl

@[simp, grind =]
lemma vacuum_countLt (n : ℤ) : vacuum.countLt n = n.toNat := by
  rw [countLt_def]
  simp only [vacuum_neg, Finset.filter_empty, Finset.card_empty, vacuum_holes, Finset.sdiff_empty,
    zero_add, Int.card_Ico, sub_zero]
  split_ifs with h <;> omega

/-- Insert (occupy) site `n` in Maya state `S`. -/
def insertSite (S : MayaState) (n : ℤ) : MayaState where
  neg := if n < 0 then insert n S.neg else S.neg
  holes := if n < 0 then S.holes else S.holes.erase n
  neg_lt x hx := by
    split_ifs at hx with hn
    · exact (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ hn) (S.neg_lt x)
    · exact S.neg_lt x hx
  holes_nonneg x hx := by
    split_ifs at hx with hn
    · exact S.holes_nonneg x hx
    · exact S.holes_nonneg x (Finset.mem_of_mem_erase hx)

/-- Definitional unfolding of `MayaState.insertSite`. -/
lemma insertSite_def (S : MayaState) (n : ℤ) :
    S.insertSite n =
      ⟨if n < 0 then insert n S.neg else S.neg,
       if n < 0 then S.holes else S.holes.erase n,
       (S.insertSite n).neg_lt, (S.insertSite n).holes_nonneg⟩ := rfl

@[simp, grind =]
lemma insertSite_neg (S : MayaState) (n : ℤ) :
    (S.insertSite n).neg = if n < 0 then insert n S.neg else S.neg := rfl

@[simp, grind =]
lemma insertSite_holes (S : MayaState) (n : ℤ) :
    (S.insertSite n).holes = if n < 0 then S.holes else S.holes.erase n := rfl

/-- Erase (vacate) site `n` in Maya state `S`. -/
def eraseSite (S : MayaState) (n : ℤ) : MayaState where
  neg := if n < 0 then S.neg.erase n else S.neg
  holes := if n < 0 then S.holes else insert n S.holes
  neg_lt x hx := by
    split_ifs at hx with hn
    · exact S.neg_lt x (Finset.mem_of_mem_erase hx)
    · exact S.neg_lt x hx
  holes_nonneg x hx := by
    split_ifs at hx with hn
    · exact S.holes_nonneg x hx
    · exact (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ not_lt.mp hn) (S.holes_nonneg x)

/-- Definitional unfolding of `MayaState.eraseSite`. -/
lemma eraseSite_def (S : MayaState) (n : ℤ) :
    S.eraseSite n =
      ⟨if n < 0 then S.neg.erase n else S.neg,
       if n < 0 then S.holes else insert n S.holes,
       (S.eraseSite n).neg_lt, (S.eraseSite n).holes_nonneg⟩ := rfl

@[simp, grind =]
lemma eraseSite_neg (S : MayaState) (n : ℤ) :
    (S.eraseSite n).neg = if n < 0 then S.neg.erase n else S.neg := rfl

@[simp, grind =]
lemma eraseSite_holes (S : MayaState) (n : ℤ) :
    (S.eraseSite n).holes = if n < 0 then S.holes else insert n S.holes := rfl

@[simp, grind =]
lemma occ_insertSite_self (S : MayaState) (n : ℤ) : (S.insertSite n).occ n = true := by
  rw [occ_def, insertSite]; split_ifs with hn <;> simp

@[simp, grind =]
lemma occ_insertSite_of_ne (S : MayaState) {n m : ℤ} (h : m ≠ n) :
    (S.insertSite n).occ m = S.occ m := by
  rw [occ_def, occ_def, insertSite]; split_ifs with hm hn hn <;> simp [h]

lemma occ_insertSite (S : MayaState) (n m : ℤ) :
    (S.insertSite n).occ m = if m = n then true else S.occ m := by
  split_ifs with h <;> [exact h ▸ S.occ_insertSite_self n; exact S.occ_insertSite_of_ne h]

@[simp, grind =]
lemma occ_eraseSite_self (S : MayaState) (n : ℤ) : (S.eraseSite n).occ n = false := by
  rw [occ_def, eraseSite]; split_ifs with hn <;> simp

@[simp, grind =]
lemma occ_eraseSite_of_ne (S : MayaState) {n m : ℤ} (h : m ≠ n) :
    (S.eraseSite n).occ m = S.occ m := by
  rw [occ_def, occ_def, eraseSite]; split_ifs with hm hn hn <;> simp [h]

lemma occ_eraseSite (S : MayaState) (n m : ℤ) :
    (S.eraseSite n).occ m = if m = n then false else S.occ m := by
  split_ifs with h <;> [exact h ▸ S.occ_eraseSite_self n; exact S.occ_eraseSite_of_ne h]

@[simp, grind =]
lemma insertSite_of_occ (S : MayaState) {n : ℤ} (h : S.occ n = true) : S.insertSite n = S :=
  ext_occ fun m ↦ by rw [occ_insertSite]; split_ifs with hm <;> [exact (hm ▸ h).symm; rfl]

@[simp, grind =]
lemma eraseSite_of_occ_eq_false (S : MayaState) {n : ℤ} (h : S.occ n = false) :
    S.eraseSite n = S :=
  ext_occ fun m ↦ by rw [occ_eraseSite]; split_ifs with hm <;> [exact (hm ▸ h).symm; rfl]

@[simp, grind =]
lemma eraseSite_insertSite_of_occ_eq_false (S : MayaState) {n : ℤ} (h : S.occ n = false) :
    (S.insertSite n).eraseSite n = S :=
  ext_occ fun m ↦ by
    rw [occ_eraseSite, occ_insertSite]; split_ifs with hm <;> [exact (hm ▸ h).symm; rfl]

@[simp, grind =]
lemma insertSite_eraseSite_of_occ (S : MayaState) {n : ℤ} (h : S.occ n = true) :
    (S.eraseSite n).insertSite n = S :=
  ext_occ fun m ↦ by
    rw [occ_insertSite, occ_eraseSite]; split_ifs with hm <;> [exact (hm ▸ h).symm; rfl]

@[grind =]
lemma insertSite_idem (S : MayaState) (n : ℤ) :
    (S.insertSite n).insertSite n = S.insertSite n :=
  insertSite_of_occ _ (S.occ_insertSite_self n)

@[grind =]
lemma eraseSite_idem (S : MayaState) (n : ℤ) :
    (S.eraseSite n).eraseSite n = S.eraseSite n :=
  eraseSite_of_occ_eq_false _ (S.occ_eraseSite_self n)

lemma insertSite_comm (S : MayaState) (m n : ℤ) :
    (S.insertSite m).insertSite n = (S.insertSite n).insertSite m :=
  ext_occ fun x ↦ by
    simp only [occ_insertSite]; by_cases hxm : x = m <;> by_cases hxn : x = n <;> simp [hxm, hxn]

lemma eraseSite_comm (S : MayaState) (m n : ℤ) :
    (S.eraseSite m).eraseSite n = (S.eraseSite n).eraseSite m :=
  ext_occ fun x ↦ by
    simp only [occ_eraseSite]; by_cases hxm : x = m <;> by_cases hxn : x = n <;> simp [hxm, hxn]

lemma insertSite_eraseSite_comm (S : MayaState) {m n : ℤ} (h : m ≠ n) :
    (S.eraseSite m).insertSite n = (S.insertSite n).eraseSite m :=
  ext_occ fun x ↦ by
    simp only [occ_insertSite, occ_eraseSite]
    by_cases hxm : x = m <;> by_cases hxn : x = n <;> simp_all

@[simp, grind =]
lemma charge_insertSite (S : MayaState) (n : ℤ) :
    (S.insertSite n).charge = if S.occ n = true then S.charge else S.charge + 1 := by
  by_cases hocc : S.occ n = true
  · rw [ite_eq_left hocc, S.insertSite_of_occ hocc]
  · rw [ite_eq_right hocc]
    rcases (S.occ_eq_false_iff n).mp (Bool.eq_false_iff.mpr hocc) with ⟨hn, hnneg⟩ | ⟨hn, hnh⟩
    · simp only [charge_def, insertSite, ite_eq_left hn, Finset.card_insert_of_notMem hnneg]
      push_cast; ring
    · have hpos : 0 < S.holes.card := Finset.card_pos.mpr ⟨n, hnh⟩
      simp only [charge_def, insertSite, ite_eq_right (not_lt.mpr hn),
        Finset.card_erase_of_mem hnh]; omega

@[simp, grind =]
lemma charge_eraseSite (S : MayaState) (n : ℤ) :
    (S.eraseSite n).charge = if S.occ n = true then S.charge - 1 else S.charge := by
  by_cases hocc : S.occ n = true
  · rw [ite_eq_left hocc]
    rcases (S.occ_iff n).mp hocc with ⟨hn, hnneg⟩ | ⟨hn, hnh⟩
    · have hpos : 0 < S.neg.card := Finset.card_pos.mpr ⟨n, hnneg⟩
      simp only [charge_def, eraseSite, ite_eq_left hn, Finset.card_erase_of_mem hnneg]; omega
    · simp only [charge_def, eraseSite, ite_eq_right (not_lt.mpr hn),
        Finset.card_insert_of_notMem hnh]; push_cast; ring
  · rw [ite_eq_right hocc, S.eraseSite_of_occ_eq_false (Bool.eq_false_iff.mpr hocc)]

/-- `countLt` as the cardinality of a single uniform filter on `Finset.Ico a n`. -/
lemma countLt_eq_card_filter_Ico (S : MayaState) (n : ℤ) {a : ℤ}
    (ha : ∀ x ∈ S.neg, a ≤ x) (ha0 : a ≤ 0) :
    S.countLt n = ((Finset.Ico a n).filter (fun x ↦ S.occ x = true)).card := by
  rw [countLt_def]
  have hneg : S.neg.filter (· < n) = (Finset.Ico a (min 0 n)).filter (fun x ↦ S.occ x = true) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Ico, S.occ_iff]
    refine ⟨fun ⟨hx, hx'⟩ ↦ ⟨⟨ha x hx, lt_min (S.neg_lt x hx) hx'⟩, Or.inl ⟨S.neg_lt x hx, hx⟩⟩,
      fun ⟨⟨_, hx'⟩, h⟩ ↦ ⟨by rcases h with ⟨_, hx⟩ | ⟨h0, _⟩ <;> [exact hx; omega], by omega⟩⟩
  rw [hneg]
  by_cases hn0 : 0 < n
  · rw [ite_eq_left hn0, min_eq_left hn0.le]
    have hpos : Finset.Ico 0 n \ S.holes = (Finset.Ico 0 n).filter (fun x ↦ S.occ x = true) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_filter]
      exact ⟨fun ⟨hx, hxh⟩ ↦ ⟨hx, by simp [occ_of_nonneg S hx.1, hxh]⟩,
        fun ⟨hx, hocc⟩ ↦ ⟨hx, by simpa [occ_of_nonneg S hx.1] using hocc⟩⟩
    have hdisj : Disjoint (Finset.Ico a 0) (Finset.Ico 0 n) :=
      Finset.disjoint_left.mpr fun x h1 h2 ↦ by simp only [Finset.mem_Ico] at h1 h2; omega
    have hsplit : Finset.Ico a n = Finset.Ico a 0 ∪ Finset.Ico 0 n := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    rw [hpos, hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  · rw [ite_eq_right hn0, add_zero, min_eq_right (not_lt.mp hn0)]

private lemma exists_lower_bound (S₁ S₂ : MayaState) (n m : ℤ) :
    ∃ a : ℤ, (∀ x ∈ S₁.neg, a ≤ x) ∧ (∀ x ∈ S₂.neg, a ≤ x) ∧ a ≤ n ∧ a ≤ m ∧ a ≤ 0 := by
  let b1 : ℕ := S₁.neg.sup Int.natAbs
  let b2 : ℕ := S₂.neg.sup Int.natAbs
  refine ⟨-(((max b1 b2 + n.natAbs + m.natAbs : ℕ) : ℤ)), ?_, ?_, by omega, by omega, by omega⟩
  · intro x hx; have := Finset.le_sup (f := Int.natAbs) hx; have := le_max_left b1 b2; omega
  · intro x hx; have := Finset.le_sup (f := Int.natAbs) hx; have := le_max_right b1 b2; omega

@[simp, grind =]
lemma countLt_insertSite_of_le (S : MayaState) {n m : ℤ} (hmn : m ≤ n) :
    (S.insertSite n).countLt m = S.countLt m := by
  obtain ⟨a, ha1, ha2, _, _, ha0⟩ := exists_lower_bound (S.insertSite n) S m n
  rw [countLt_eq_card_filter_Ico _ m ha1 ha0, countLt_eq_card_filter_Ico S m ha2 ha0]
  congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_Ico]
  exact and_congr_right fun hx ↦ by rw [occ_insertSite_of_ne S (by omega : x ≠ n)]

@[simp, grind =]
lemma countLt_insertSite_of_gt (S : MayaState) {n m : ℤ} (hnm : n < m) :
    (S.insertSite n).countLt m = if S.occ n = true then S.countLt m else S.countLt m + 1 := by
  by_cases hocc : S.occ n = true
  · rw [ite_eq_left hocc, S.insertSite_of_occ hocc]
  · rw [ite_eq_right hocc]
    obtain ⟨a, ha1, ha2, _, han, ha0⟩ := exists_lower_bound (S.insertSite n) S m n
    rw [countLt_eq_card_filter_Ico _ m ha1 ha0, countLt_eq_card_filter_Ico S m ha2 ha0]
    have hset : (Finset.Ico a m).filter (fun x ↦ (S.insertSite n).occ x = true) =
        insert n ((Finset.Ico a m).filter (fun x ↦ S.occ x = true)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, occ_insertSite]
      by_cases hxn : x = n <;> simp [hxn, han, hnm]
    have hnot : n ∉ (Finset.Ico a m).filter (fun x ↦ S.occ x = true) := fun hm ↦
      hocc (Finset.mem_filter.mp hm).2
    rw [hset, Finset.card_insert_of_notMem hnot]

lemma countLt_insertSite (S : MayaState) (n m : ℤ) :
    (S.insertSite n).countLt m =
      if n < m ∧ S.occ n = false then S.countLt m + 1 else S.countLt m := by
  rcases lt_or_ge n m with hnm | hmn
  · rw [countLt_insertSite_of_gt S hnm]; cases h : S.occ n <;> simp [hnm]
  · rw [countLt_insertSite_of_le S hmn]; simp [not_lt.mpr hmn]

@[simp, grind =]
lemma countLt_eraseSite_of_le (S : MayaState) {n m : ℤ} (hmn : m ≤ n) :
    (S.eraseSite n).countLt m = S.countLt m := by
  obtain ⟨a, ha1, ha2, _, _, ha0⟩ := exists_lower_bound (S.eraseSite n) S m n
  rw [countLt_eq_card_filter_Ico _ m ha1 ha0, countLt_eq_card_filter_Ico S m ha2 ha0]
  congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_Ico]
  exact and_congr_right fun hx ↦ by rw [occ_eraseSite_of_ne S (by omega : x ≠ n)]

@[simp, grind =]
lemma countLt_eraseSite_of_gt (S : MayaState) {n m : ℤ} (hnm : n < m) :
    (S.eraseSite n).countLt m = if S.occ n = true then S.countLt m - 1 else S.countLt m := by
  by_cases hocc : S.occ n = true
  · rw [ite_eq_left hocc]
    have heq := countLt_insertSite_of_gt (S.eraseSite n) hnm
    rw [S.insertSite_eraseSite_of_occ hocc, ite_eq_right (by simp)] at heq; omega
  · rw [ite_eq_right hocc, S.eraseSite_of_occ_eq_false (Bool.eq_false_iff.mpr hocc)]

lemma countLt_eraseSite (S : MayaState) (n m : ℤ) :
    (S.eraseSite n).countLt m =
      if n < m ∧ S.occ n = true then S.countLt m - 1 else S.countLt m := by
  rcases lt_or_ge n m with hnm | hmn
  · rw [countLt_eraseSite_of_gt S hnm]; cases h : S.occ n <;> simp [hnm]
  · rw [countLt_eraseSite_of_le S hmn]; simp [not_lt.mpr hmn]

lemma countLt_mono (S : MayaState) {m n : ℤ} (hmn : m ≤ n) : S.countLt m ≤ S.countLt n := by
  obtain ⟨a, ha, _, _, _, ha0⟩ := exists_lower_bound S S m n
  rw [countLt_eq_card_filter_Ico S m ha ha0, countLt_eq_card_filter_Ico S n ha ha0]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right hmn))

lemma countLt_add_card_filter_Ico (S : MayaState) {m n : ℤ} (hmn : m ≤ n) :
    S.countLt m + ((Finset.Ico m n).filter (fun x ↦ S.occ x = true)).card = S.countLt n := by
  obtain ⟨a, ha, _, ham, _, ha0⟩ := exists_lower_bound S S m n
  rw [countLt_eq_card_filter_Ico S m ha ha0, countLt_eq_card_filter_Ico S n ha ha0]
  have hsplit : Finset.Ico a n = Finset.Ico a m ∪ Finset.Ico m n := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico a m) (Finset.Ico m n) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by simp only [Finset.mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]

end MayaState

/-- Explicit natural-number width bound of a Maya state `S`: the sum of its maximal negative
particle depth and its minimal tail-filling threshold. For every `n < -(mayaBound S : ℤ)` one has
`S.occ n = false`, and for every `n ≥ (mayaBound S : ℤ)` one has `S.occ n = true`. -/
def mayaBound (S : MayaState) : ℕ :=
  S.neg.sup Int.natAbs + S.holes.sup (fun x ↦ x.toNat + 1)

/-- Definitional unfolding of `mayaBound`. -/
lemma mayaBound_def (S : MayaState) :
    mayaBound S = S.neg.sup Int.natAbs + S.holes.sup (fun x ↦ x.toNat + 1) := rfl

@[simp, grind =] lemma mayaBound_vacuum : mayaBound MayaState.vacuum = 0 := by simp [mayaBound_def]

lemma neg_ge_neg_mayaBound (S : MayaState) {x : ℤ} (hx : x ∈ S.neg) :
    -(mayaBound S : ℤ) ≤ x := by
  have := S.neg_lt x hx; have := Finset.le_sup (f := Int.natAbs) hx; rw [mayaBound_def]; omega

lemma holes_lt_mayaBound (S : MayaState) {x : ℤ} (hx : x ∈ S.holes) :
    x < (mayaBound S : ℤ) := by
  have := S.holes_nonneg x hx
  have := Finset.le_sup (f := fun y : ℤ ↦ y.toNat + 1) hx; rw [mayaBound_def]; omega

lemma occ_eq_false_of_lt_neg_mayaBound (S : MayaState) {n : ℤ} (hn : n < -(mayaBound S : ℤ)) :
    S.occ n = false := by
  rw [S.occ_eq_false_iff]
  exact Or.inl ⟨by omega, fun hmem ↦ by have := neg_ge_neg_mayaBound S hmem; omega⟩

lemma occ_eq_true_of_mayaBound_le (S : MayaState) {n : ℤ} (hn : (mayaBound S : ℤ) ≤ n) :
    S.occ n = true := by
  rw [S.occ_iff]
  exact Or.inr ⟨by omega, fun hmem ↦ by have := holes_lt_mayaBound S hmem; omega⟩

/-! ### Bijection with Young diagrams and rim-hook correspondence -/

private lemma mayaSeq_lt_mayaSeq (μ : YoungDiagram) {i j : ℕ} (hij : i < j) :
    (i : ℤ) - (μ.rowLen i : ℤ) < (j : ℤ) - (μ.rowLen j : ℤ) := by
  have hanti := μ.rowLen_anti i j hij.le
  omega

private lemma strictMono_mayaSeq (μ : YoungDiagram) :
    StrictMono (fun j : ℕ ↦ (j : ℤ) - (μ.rowLen j : ℤ)) :=
  fun _ _ hij ↦ mayaSeq_lt_mayaSeq μ hij

private lemma mayaSeq_eq_self_of_colLen_le (μ : YoungDiagram) {j : ℕ} (hj : μ.colLen 0 ≤ j) :
    (j : ℤ) - (μ.rowLen j : ℤ) = j := by
  rw [μ.rowLen_eq_zero_iff.mpr hj, Nat.cast_zero, sub_zero]

/-- The charge-zero Maya state `M(μ)` associated to a Young diagram `μ`, whose occupied sites are
`{(j : ℤ) - (μ.rowLen j : ℤ) | j : ℕ}`. -/
def mayaOfYoungDiagram (μ : YoungDiagram) : MayaState where
  neg := ((Finset.range (μ.colLen 0)).image fun j : ℕ ↦ (j : ℤ) - (μ.rowLen j : ℤ)).filter (· < 0)
  holes := Finset.Ico (0 : ℤ) (μ.colLen 0) \
    ((Finset.range (μ.colLen 0)).image fun j : ℕ ↦ (j : ℤ) - (μ.rowLen j : ℤ))
  neg_lt _ hx := (Finset.mem_filter.mp hx).2
  holes_nonneg _ hx := (Finset.mem_Ico.mp (Finset.mem_sdiff.mp hx).1).1

/-- Definitional unfolding of `mayaOfYoungDiagram`. -/
lemma mayaOfYoungDiagram_def (μ : YoungDiagram) :
    mayaOfYoungDiagram μ =
      ⟨((Finset.range (μ.colLen 0)).image fun j : ℕ ↦ (j : ℤ) - (μ.rowLen j : ℤ)).filter (· < 0),
       Finset.Ico (0 : ℤ) (μ.colLen 0) \
         ((Finset.range (μ.colLen 0)).image fun j : ℕ ↦ (j : ℤ) - (μ.rowLen j : ℤ)),
       (mayaOfYoungDiagram μ).neg_lt, (mayaOfYoungDiagram μ).holes_nonneg⟩ := rfl

@[simp, grind =]
lemma mayaOfYoungDiagram_neg (μ : YoungDiagram) :
    (mayaOfYoungDiagram μ).neg =
      ((Finset.range (μ.colLen 0)).image fun j : ℕ ↦ (j : ℤ) - (μ.rowLen j : ℤ)).filter
        (· < 0) := rfl

@[simp, grind =]
lemma mayaOfYoungDiagram_holes (μ : YoungDiagram) :
    (mayaOfYoungDiagram μ).holes =
      Finset.Ico (0 : ℤ) (μ.colLen 0) \
        ((Finset.range (μ.colLen 0)).image fun j : ℕ ↦ (j : ℤ) - (μ.rowLen j : ℤ)) := rfl

/-- Site `n : ℤ` is occupied in `mayaOfYoungDiagram μ` if and only if `n = j - μ.rowLen j` for some
row index `j : ℕ`. -/
theorem occ_mayaOfYoungDiagram_iff (μ : YoungDiagram) (n : ℤ) :
    (mayaOfYoungDiagram μ).occ n = true ↔ ∃ j : ℕ, (j : ℤ) - (μ.rowLen j : ℤ) = n := by
  rw [MayaState.occ_iff, mayaOfYoungDiagram_neg, mayaOfYoungDiagram_holes]
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, Finset.mem_sdiff,
    Finset.mem_Ico, not_and, Classical.not_not]
  constructor
  · rintro (⟨_, ⟨j, _, rfl⟩, _⟩ | ⟨hn0, hh⟩)
    · exact ⟨j, rfl⟩
    · by_cases hlt : n < (μ.colLen 0 : ℤ)
      · obtain ⟨j, _, rfl⟩ := hh ⟨hn0, hlt⟩; exact ⟨j, rfl⟩
      · refine ⟨n.toNat, ?_⟩
        rw [mayaSeq_eq_self_of_colLen_le μ (by omega)]; omega
  · rintro ⟨j, rfl⟩
    have hjlt : (j : ℤ) - (μ.rowLen j : ℤ) < μ.colLen 0 → j < μ.colLen 0 := fun h ↦ by
      by_contra hge; have := mayaSeq_eq_self_of_colLen_le μ (not_lt.mp hge); omega
    rcases lt_or_ge ((j : ℤ) - (μ.rowLen j : ℤ)) 0 with hlt | hge
    · exact Or.inl ⟨hlt, ⟨j, hjlt (by omega), rfl⟩, hlt⟩
    · exact Or.inr ⟨hge, fun ⟨_, hlt⟩ ↦ ⟨j, hjlt hlt, rfl⟩⟩

theorem occ_mayaOfYoungDiagram_eq_false_iff (μ : YoungDiagram) (n : ℤ) :
    (mayaOfYoungDiagram μ).occ n = false ↔ ∀ j : ℕ, (j : ℤ) - (μ.rowLen j : ℤ) ≠ n := by
  rw [← Bool.not_eq_true, occ_mayaOfYoungDiagram_iff]; push Not; rfl

/-- For every Young diagram `μ`, `mayaOfYoungDiagram μ` has fermionic charge `0`. -/
@[simp, grind =]
theorem mayaOfYoungDiagram_charge (μ : YoungDiagram) : (mayaOfYoungDiagram μ).charge = 0 := by
  let R := μ.colLen 0
  let img := (Finset.range R).image fun j : ℕ ↦ (j : ℤ) - (μ.rowLen j : ℤ)
  have himg_card : img.card = R := by
    rw [Finset.card_image_of_injective _ (strictMono_mayaSeq μ).injective, Finset.card_range]
  have himg_split : img \ Finset.Ico (0 : ℤ) R = img.filter (· < 0) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_filter]
    refine ⟨fun ⟨hx, hnot⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hx0⟩ ↦ ⟨hx, fun h ↦ by omega⟩⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hj; omega
  have h1 := Finset.card_sdiff_add_card_inter img (Finset.Ico (0 : ℤ) R)
  have h2 := Finset.card_sdiff_add_card_inter (Finset.Ico (0 : ℤ) R) img
  rw [himg_split, himg_card] at h1
  rw [Finset.inter_comm, Int.card_Ico] at h2
  rw [MayaState.charge_def, mayaOfYoungDiagram_neg, mayaOfYoungDiagram_holes]
  change ((img.filter (· < 0)).card : ℤ) - ((Finset.Ico (0 : ℤ) R \ img).card : ℤ) = 0
  omega

/-- The empty Young diagram corresponds to `MayaState.vacuum`. -/
@[simp, grind =]
theorem mayaOfYoungDiagram_bot : mayaOfYoungDiagram ⊥ = MayaState.vacuum := by
  apply MayaState.ext_occ; intro n
  rw [MayaState.vacuum_occ]
  by_cases hn : 0 ≤ n
  · simp only [hn, decide_true, occ_mayaOfYoungDiagram_iff]; exact ⟨n.toNat, by simp; omega⟩
  · simp only [hn, decide_false, occ_mayaOfYoungDiagram_eq_false_iff]; intro j; simp; omega

/-- `mayaOfYoungDiagram` is injective. -/
theorem mayaOfYoungDiagram_injective : Function.Injective mayaOfYoungDiagram := by
  intro μ₁ μ₂ h
  let R := max (μ₁.colLen 0) (μ₂.colLen 0) + 1
  let f₁ : Fin R → ℤ := fun j ↦ (j : ℤ) - (μ₁.rowLen j : ℤ)
  let f₂ : Fin R → ℤ := fun j ↦ (j : ℤ) - (μ₂.rowLen j : ℤ)
  have hrange : Set.range f₁ = Set.range f₂ := by
    ext x
    have hocc (μ : YoungDiagram) (hR : μ.colLen 0 < R) :
        (∃ j : Fin R, (j : ℤ) - (μ.rowLen j : ℤ) = x) ↔
          (mayaOfYoungDiagram μ).occ x = true ∧ x < R := by
      rw [occ_mayaOfYoungDiagram_iff]
      refine ⟨fun ⟨⟨j, hj⟩, hxj⟩ ↦ ⟨⟨j, hxj⟩, by omega⟩, fun ⟨⟨j, hxj⟩, hxR⟩ ↦ ?_⟩
      have hjR : j < R := by
        by_contra hge
        have := mayaSeq_eq_self_of_colLen_le μ (hR.le.trans (not_lt.mp hge)); omega
      exact ⟨⟨j, hjR⟩, hxj⟩
    simp only [Set.mem_range, f₁, f₂]
    rw [hocc μ₁ (by omega), hocc μ₂ (by omega), h]
  have hm₁ : StrictMono f₁ := fun _ _ hab ↦ mayaSeq_lt_mayaSeq μ₁ hab
  have hm₂ : StrictMono f₂ := fun _ _ hab ↦ mayaSeq_lt_mayaSeq μ₂ hab
  have hfeq : f₁ = f₂ := (hm₁.range_inj_of_wellFoundedLT hm₂).mp hrange
  apply YoungDiagram.rowLen_injective; funext j
  by_cases hj : j < R
  · have := congrFun hfeq ⟨j, hj⟩; simp only [f₁, f₂] at this; omega
  · rw [μ₁.rowLen_eq_zero_iff.mpr (by omega), μ₂.rowLen_eq_zero_iff.mpr (by omega)]

private lemma orderIso_fin_growth_le {B : ℕ} {s : Finset ℤ} {hcard : s.card = B}
    (i : Fin B) (d : ℕ) (h : (i : ℕ) + d < B) :
    ((s.orderIsoOfFin hcard i : s) : ℤ) + (d : ℤ) ≤
      ((s.orderIsoOfFin hcard ⟨(i : ℕ) + d, h⟩ : s) : ℤ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega)
    have h2 : ((s.orderIsoOfFin hcard ⟨(i : ℕ) + d, by omega⟩ : s) : ℤ) <
        ((s.orderIsoOfFin hcard ⟨(i : ℕ) + (d + 1), h⟩ : s) : ℤ) :=
      Subtype.mk_lt_mk.mp ((s.orderIsoOfFin hcard).strictMono (Fin.mk_lt_mk.mpr (by omega)))
    omega

private lemma orderIso_fin_le_idx {B : ℕ} {s : Finset ℤ} {hcard : s.card = B}
    (hs : ∀ x ∈ s, x < (B : ℤ)) (i : Fin B) :
    ((s.orderIsoOfFin hcard i : s) : ℤ) ≤ (i : ℤ) := by
  have hiB : (i : ℕ) < B := i.isLt
  have htop := orderIso_fin_growth_le (hcard := hcard) i (B - 1 - (i : ℕ)) (by omega)
  have hlt_B := hs _ (s.orderIsoOfFin hcard ⟨(i : ℕ) + (B - 1 - (i : ℕ)), by omega⟩).property
  omega

/-- Finite window of occupied sites of `S` inside `[-(mayaBound S), mayaBound S)`. -/
def mayaOccWindow (S : MayaState) : Finset ℤ :=
  (Finset.Ico (-(mayaBound S : ℤ)) (mayaBound S : ℤ)).filter (fun x ↦ S.occ x = true)

lemma card_mayaOccWindow_of_charge_zero {S : MayaState} (hS : S.charge = 0) :
    (mayaOccWindow S).card = mayaBound S := by
  let B := mayaBound S
  have hsub : S.holes ⊆ Finset.Ico 0 (B : ℤ) := fun x hx ↦
    Finset.mem_Ico.mpr ⟨S.holes_nonneg x hx, holes_lt_mayaBound S hx⟩
  have hpos_card := Finset.card_sdiff_add_card_eq_card hsub
  rw [Int.card_Ico] at hpos_card
  have hsplit : mayaOccWindow S = S.neg ∪ (Finset.Ico 0 (B : ℤ) \ S.holes) := by
    ext x; simp only [mayaOccWindow, Finset.mem_filter, Finset.mem_Ico, Finset.mem_union,
      Finset.mem_sdiff, S.occ_iff]
    exact ⟨fun ⟨hx, h⟩ ↦ h.elim (fun ⟨_, hxn⟩ ↦ Or.inl hxn)
        (fun ⟨hx0, hxh⟩ ↦ Or.inr ⟨⟨hx0, hx.2⟩, hxh⟩),
      fun h ↦ h.elim (fun hx ↦ ⟨⟨neg_ge_neg_mayaBound S hx, by have := S.neg_lt x hx; omega⟩,
        Or.inl ⟨S.neg_lt x hx, hx⟩⟩) (fun ⟨hx, hxh⟩ ↦ ⟨⟨by omega, hx.2⟩, Or.inr ⟨hx.1, hxh⟩⟩)⟩
  have hdisj : Disjoint S.neg (Finset.Ico 0 (B : ℤ) \ S.holes) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      have := S.neg_lt x h1; simp only [Finset.mem_sdiff, Finset.mem_Ico] at h2; omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj, MayaState.charge_def] at *; omega

lemma antitone_rowLensOfChargeZeroMaya {S : MayaState} (hS : S.charge = 0) :
    Antitone (fun i : Fin (mayaBound S) ↦
      ((i : ℤ) - (((mayaOccWindow S).orderIsoOfFin
        (card_mayaOccWindow_of_charge_zero hS) i : mayaOccWindow S) : ℤ)).toNat) := by
  intro i j hij
  have hij_nat : (i : ℕ) ≤ (j : ℕ) := Fin.le_def.mp hij
  have hgrowth := orderIso_fin_growth_le (hcard := card_mayaOccWindow_of_charge_zero hS)
    i ((j : ℕ) - (i : ℕ)) (by omega)
  have hj_eq : (⟨(i : ℕ) + ((j : ℕ) - (i : ℕ)), by omega⟩ : Fin (mayaBound S)) = j := by
    ext; dsimp only; omega
  rw [hj_eq] at hgrowth
  exact Int.toNat_le_toNat (by omega)

/-- Inverse map reconstructing a Young diagram from a charge-zero Maya state `S` by sorting the
occupied sites of `S` in `[-(mayaBound S), mayaBound S)`. -/
def youngDiagramOfChargeZeroMaya (S : MayaState) (hS : S.charge = 0) : YoungDiagram :=
  YoungDiagram.ofRowLensFin
    (fun i : Fin (mayaBound S) ↦
      ((i : ℤ) - (((mayaOccWindow S).orderIsoOfFin
        (card_mayaOccWindow_of_charge_zero hS) i : mayaOccWindow S) : ℤ)).toNat)
    (antitone_rowLensOfChargeZeroMaya hS)

@[simp, grind =]
theorem mayaOfYoungDiagram_youngDiagramOfChargeZeroMaya (S : MayaState) (hS : S.charge = 0) :
    mayaOfYoungDiagram (youngDiagramOfChargeZeroMaya S hS) = S := by
  apply MayaState.ext_occ; intro n
  rw [Bool.eq_iff_iff, occ_mayaOfYoungDiagram_iff]
  have hlt_B : ∀ x ∈ mayaOccWindow S, x < (mayaBound S : ℤ) := fun _ hx ↦
    (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).2
  have hμ_col : (youngDiagramOfChargeZeroMaya S hS).colLen 0 ≤ mayaBound S :=
    YoungDiagram.colLen_zero_ofRowLensFin_le _ _
  set e := (mayaOccWindow S).orderIsoOfFin (card_mayaOccWindow_of_charge_zero hS)
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hjB : j < mayaBound S
    · let i : Fin (mayaBound S) := ⟨j, hjB⟩
      have hle : ((e i : mayaOccWindow S) : ℤ) ≤ (i : ℤ) := orderIso_fin_le_idx hlt_B i
      have hrow := YoungDiagram.rowLen_ofRowLensFin
        (fun k : Fin (mayaBound S) ↦ ((k : ℤ) - ((e k : mayaOccWindow S) : ℤ)).toNat)
        (antitone_rowLensOfChargeZeroMaya hS) i
      change (youngDiagramOfChargeZeroMaya S hS).rowLen j =
        ((i : ℤ) - ((e i : mayaOccWindow S) : ℤ)).toNat at hrow
      have hi : (i : ℤ) = (j : ℤ) := rfl
      rw [hrow, Int.toNat_of_nonneg (by omega),
        show (j : ℤ) - ((i : ℤ) - ((e i : mayaOccWindow S) : ℤ)) =
          ((e i : mayaOccWindow S) : ℤ) by omega]
      exact (Finset.mem_filter.mp (e i).property).2
    · rw [mayaSeq_eq_self_of_colLen_le _ (hμ_col.trans (not_lt.mp hjB))]
      exact occ_eq_true_of_mayaBound_le S (by have := not_lt.mp hjB; omega)
  · intro hocc
    by_cases hnB : n < (mayaBound S : ℤ)
    · have hn_ge : -(mayaBound S : ℤ) ≤ n := by
        by_contra hlt
        exact absurd (occ_eq_false_of_lt_neg_mayaBound S (not_le.mp hlt)) (by simp [hocc])
      let i : Fin (mayaBound S) :=
        e.symm ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hn_ge, hnB⟩, hocc⟩⟩
      have hei : ((e i : mayaOccWindow S) : ℤ) = n := congrArg Subtype.val (e.apply_symm_apply _)
      have hle : ((e i : mayaOccWindow S) : ℤ) ≤ (i : ℤ) := orderIso_fin_le_idx hlt_B i
      refine ⟨i, ?_⟩
      rw [youngDiagramOfChargeZeroMaya, YoungDiagram.rowLen_ofRowLensFin]
      change (i : ℤ) - (((i : ℤ) - ((e i : mayaOccWindow S) : ℤ)).toNat : ℤ) = n
      rw [Int.toNat_of_nonneg (by omega)]; omega
    · refine ⟨n.toNat, ?_⟩
      rw [mayaSeq_eq_self_of_colLen_le _ (hμ_col.trans (by omega))]; omega

@[simp, grind =]
theorem youngDiagramOfChargeZeroMaya_mayaOfYoungDiagram (μ : YoungDiagram) :
    youngDiagramOfChargeZeroMaya (mayaOfYoungDiagram μ) (mayaOfYoungDiagram_charge μ) = μ :=
  mayaOfYoungDiagram_injective (mayaOfYoungDiagram_youngDiagramOfChargeZeroMaya _ _)

/-- Canonical bijection between Young diagrams and charge-zero Maya states. -/
def youngDiagramEquivChargeZeroMaya : YoungDiagram ≃ { S : MayaState // S.charge = 0 } where
  toFun μ := ⟨mayaOfYoungDiagram μ, mayaOfYoungDiagram_charge μ⟩
  invFun S := youngDiagramOfChargeZeroMaya S.val S.property
  left_inv μ := youngDiagramOfChargeZeroMaya_mayaOfYoungDiagram μ
  right_inv S := Subtype.ext (mayaOfYoungDiagram_youngDiagramOfChargeZeroMaya S.val S.property)

@[simp, grind =]
lemma youngDiagramEquivChargeZeroMaya_apply_coe (μ : YoungDiagram) :
    (youngDiagramEquivChargeZeroMaya μ : MayaState) = mayaOfYoungDiagram μ := rfl

@[simp, grind =]
lemma youngDiagramEquivChargeZeroMaya_symm_apply (S : { S : MayaState // S.charge = 0 }) :
    youngDiagramEquivChargeZeroMaya.symm S = youngDiagramOfChargeZeroMaya S.val S.property := rfl

private lemma sub_betaNumber_eq_mayaSeq (μ : YoungDiagram) {R j : ℕ} (hj : j < R) :
    (R : ℤ) - 1 - (μ.betaNumber R j : ℤ) = (j : ℤ) - (μ.rowLen j : ℤ) := by
  rw [YoungDiagram.betaNumber_def]
  omega

/-- The set of rows of a rim hook `μ / ν` equals the closed interval from its minimum row to its
maximum row. -/
lemma rimHookRows_eq_Icc_min_max {μ ν : YoungDiagram} (h : μ.IsRimHook ν) :
    μ.rimHookRows ν =
      Finset.Icc ((μ.rimHookRows ν).min' h.rimHookRows_nonempty)
        ((μ.rimHookRows ν).max' h.rimHookRows_nonempty) := by
  let hne := h.rimHookRows_nonempty
  ext i
  refine ⟨fun hi ↦ Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hi, Finset.le_max' _ _ hi⟩,
    fun hi ↦ YoungDiagram.mem_rimHookRows.mpr ?_⟩
  exact h.ordConnected.out' (YoungDiagram.mem_rimHookRows.mp ((μ.rimHookRows ν).min'_mem hne))
    (YoungDiagram.mem_rimHookRows.mp ((μ.rimHookRows ν).max'_mem hne)) (Finset.mem_Icc.mp hi)

/-- Forward rim-hook Maya transition: if `μ / ν` is a rim hook of size `r` (`μ.card = ν.card + r`)
meeting rows `Finset.Icc a b`, then `src := b - ν.rowLen b` is occupied in `mayaOfYoungDiagram ν`,
`dst := src - r = a - μ.rowLen a` is unoccupied in `mayaOfYoungDiagram ν`,
`mayaOfYoungDiagram μ = ((mayaOfYoungDiagram ν).eraseSite src).insertSite dst`, and the number of
occupied sites of `mayaOfYoungDiagram ν` in `[dst, src)` equals `μ.rimHookHeight ν`. -/
theorem mayaOfYoungDiagram_of_isRimHook {μ ν : YoungDiagram} {a b r : ℕ}
    (h : μ.IsRimHook ν) (hab : μ.rimHookRows ν = Finset.Icc a b) (hcard : μ.card = ν.card + r) :
    let src : ℤ := (b : ℤ) - (ν.rowLen b : ℤ)
    let dst : ℤ := src - (r : ℤ)
    dst = (a : ℤ) - (μ.rowLen a : ℤ) ∧
      (mayaOfYoungDiagram ν).occ src = true ∧
      (mayaOfYoungDiagram ν).occ dst = false ∧
      mayaOfYoungDiagram μ = ((mayaOfYoungDiagram ν).eraseSite src).insertSite dst ∧
      (mayaOfYoungDiagram ν).countLt src - (mayaOfYoungDiagram ν).countLt dst =
        μ.rimHookHeight ν := by
  intro src dst
  have hab_le : a ≤ b := h.le_of_rimHookRows_eq_Icc hab
  let R := max (μ.colLen 0) (ν.colLen 0) + b + 1
  have hbR : b < R := by omega
  have haR : a < R := by omega
  have hbeta_card := h.card_add_betaNumber hab hbR
  have hdst_eq : dst = (a : ℤ) - (μ.rowLen a : ℤ) := by
    have h1 := sub_betaNumber_eq_mayaSeq ν hbR
    have h2 := sub_betaNumber_eq_mayaSeq μ haR
    dsimp only [dst, src]
    omega
  have hsrc_occ : (mayaOfYoungDiagram ν).occ src = true :=
    (occ_mayaOfYoungDiagram_iff ν src).mpr ⟨b, rfl⟩
  have hdst_free : (mayaOfYoungDiagram ν).occ dst = false := by
    rw [occ_mayaOfYoungDiagram_eq_false_iff]
    intro j hj
    by_cases hjR : j < R
    · have hne := h.betaNumber_ne_betaNumber_add hab hjR hbR
      have hsub : μ.card - ν.card = r := by omega
      rw [hsub] at hne
      have h1 := sub_betaNumber_eq_mayaSeq ν hjR
      have h2 := sub_betaNumber_eq_mayaSeq ν hbR
      exact hne (by dsimp only [dst, src] at hj; omega)
    · have hge : ν.colLen 0 ≤ j := by omega
      rw [mayaSeq_eq_self_of_colLen_le ν hge] at hj
      have hbcol := h.lt_colLen_of_rimHookRows_eq_Icc hab
      have hrpos : 0 < r := by have := h.card_lt; omega
      dsimp only [dst, src] at hj
      omega
  have hstep_maya : ∀ i, a ≤ i → i < b →
      (i : ℤ) - (ν.rowLen i : ℤ) = ((i + 1 : ℕ) : ℤ) - (μ.rowLen (i + 1) : ℤ) := by
    intro i hai hib
    have hstep := h.betaNumber_eq_betaNumber_succ (r := R) hab hai hib hbR
    have h1 := sub_betaNumber_eq_mayaSeq ν (R := R) (j := i) (by omega)
    have h2 := sub_betaNumber_eq_mayaSeq μ (R := R) (j := i + 1) (by omega)
    omega
  have hrow_eq : ∀ j, j < a ∨ b < j → ν.rowLen j = μ.rowLen j := fun j hj ↦
    YoungDiagram.rowLen_eq_of_notMem_rimHookRows h.le
      (by rw [hab, Finset.mem_Icc]; omega)
  have hmaya_eq : mayaOfYoungDiagram μ = ((mayaOfYoungDiagram ν).eraseSite src).insertSite dst := by
    apply MayaState.ext_occ; intro n
    rw [MayaState.occ_insertSite, MayaState.occ_eraseSite]
    by_cases hndst : n = dst
    · subst hndst; rw [ite_eq_left rfl]
      exact (occ_mayaOfYoungDiagram_iff μ dst).mpr ⟨a, hdst_eq.symm⟩
    · rw [ite_eq_right hndst]
      by_cases hnsrc : n = src
      · subst hnsrc; rw [ite_eq_left rfl, occ_mayaOfYoungDiagram_eq_false_iff]; intro j hj
        rcases lt_trichotomy j a with hja | rfl | haj
        · have := mayaSeq_lt_mayaSeq μ hja; have hrpos : 0 < r := by have := h.card_lt; omega
          dsimp only [dst, src] at hdst_eq hj; omega
        · exact hndst (hj.symm.trans hdst_eq.symm)
        · rcases le_or_gt j b with hjb | hbj
          · have hm := hstep_maya (j - 1) (by omega) (by omega)
            rw [show j - 1 + 1 = j by omega] at hm
            have := mayaSeq_lt_mayaSeq ν (i := j - 1) (j := b) (by omega)
            dsimp only [src] at hj; omega
          · have := hrow_eq j (Or.inr hbj); have := mayaSeq_lt_mayaSeq ν hbj
            dsimp only [src] at hj; omega
      · rw [ite_eq_right hnsrc, Bool.eq_iff_iff, occ_mayaOfYoungDiagram_iff,
          occ_mayaOfYoungDiagram_iff]
        constructor <;> rintro ⟨j, rfl⟩
        · rcases lt_or_ge j a with hja | haj
          · exact ⟨j, by rw [hrow_eq j (Or.inl hja)]⟩
          · rcases eq_or_lt_of_le haj with rfl | haj'
            · exact absurd hdst_eq.symm hndst
            · rcases le_or_gt j b with hjb | hbj
              · refine ⟨j - 1, ?_⟩
                have hm := hstep_maya (j - 1) (by omega) (by omega)
                rwa [show j - 1 + 1 = j by omega] at hm
              · exact ⟨j, by rw [hrow_eq j (Or.inr hbj)]⟩
        · rcases lt_or_ge j a with hja | haj
          · exact ⟨j, by rw [← hrow_eq j (Or.inl hja)]⟩
          · rcases lt_trichotomy j b with hjb | rfl | hbj
            · exact ⟨j + 1, (hstep_maya j haj hjb).symm⟩
            · exact absurd rfl hnsrc
            · exact ⟨j, by rw [← hrow_eq j (Or.inr hbj)]⟩
  refine ⟨hdst_eq, hsrc_occ, hdst_free, hmaya_eq, ?_⟩
  have hrpos : 0 < r := by have := h.card_lt; omega
  have hcount := (mayaOfYoungDiagram ν).countLt_add_card_filter_Ico
    (show dst ≤ src by dsimp [dst]; omega)
  have hbij : ((Finset.Ico dst src).filter (fun x ↦ (mayaOfYoungDiagram ν).occ x = true)) =
      (Finset.Ico a b).image (fun i : ℕ ↦ (i : ℤ) - (ν.rowLen i : ℤ)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico, occ_mayaOfYoungDiagram_iff, Finset.mem_image]
    constructor
    · rintro ⟨⟨hdx, hxs⟩, j, rfl⟩; refine ⟨j, ⟨?_, ?_⟩, rfl⟩
      · by_contra hlt_a; have hja : j < a := not_le.mp hlt_a
        have := hrow_eq j (Or.inl hja); have := mayaSeq_lt_mayaSeq μ hja; omega
      · by_contra hge_b; rcases eq_or_lt_of_le (not_lt.mp hge_b) with rfl | hbj'
        · exact lt_irrefl src hxs
        · have := mayaSeq_lt_mayaSeq ν hbj'; dsimp only [src] at hxs; omega
    · rintro ⟨i, ⟨hai, hib⟩, rfl⟩
      have hm := hstep_maya i hai hib
      have hsm := mayaSeq_lt_mayaSeq μ (show a < i + 1 by omega)
      exact ⟨⟨by omega, mayaSeq_lt_mayaSeq ν hib⟩, i, rfl⟩
  rw [hbij, Finset.card_image_of_injective _ (strictMono_mayaSeq ν).injective, Nat.card_Ico]
    at hcount
  rw [YoungDiagram.rimHookHeight_eq_sub hab]; omega

/-- Converse rim-hook Maya transition: for every `ν : YoungDiagram`, `r : ℕ`, and `src : ℤ` such
that `src` is occupied in `mayaOfYoungDiagram ν` and `src - r` is unoccupied in
`mayaOfYoungDiagram ν`, there exists a unique `μ : YoungDiagram` with `μ.IsRimHook ν`,
`μ.card = ν.card + r`, and
`mayaOfYoungDiagram μ = ((mayaOfYoungDiagram ν).eraseSite src).insertSite (src - r)`. -/
theorem exists_isRimHook_of_maya_hop (ν : YoungDiagram) {r : ℕ} {src : ℤ}
    (hsrc : (mayaOfYoungDiagram ν).occ src = true)
    (hdst : (mayaOfYoungDiagram ν).occ (src - r) = false) :
    ∃! μ : YoungDiagram, μ.IsRimHook ν ∧ μ.card = ν.card + r ∧
      mayaOfYoungDiagram μ = ((mayaOfYoungDiagram ν).eraseSite src).insertSite (src - r) := by
  obtain ⟨b, hb⟩ := (occ_mayaOfYoungDiagram_iff ν src).mp hsrc
  let R := max (ν.colLen 0) (b + r) + 1
  have hfree : ∀ i < R, ν.betaNumber R i ≠ ν.betaNumber R b + r := fun i hiR heq ↦
    (occ_mayaOfYoungDiagram_eq_false_iff ν (src - r)).mp hdst i
      (by have := sub_betaNumber_eq_mayaSeq ν hiR
          have := sub_betaNumber_eq_mayaSeq ν (show b < R by omega); omega)
  obtain ⟨μ, hrim, _, hcard, a, hab⟩ :=
    YoungDiagram.exists_isRimHook_rimHookRows_eq_Icc (by omega : ν.colLen 0 ≤ R) (by omega) hfree
  obtain ⟨_, _, _, hmaya, _⟩ := mayaOfYoungDiagram_of_isRimHook hrim hab hcard
  rw [hb] at hmaya
  exact ⟨μ, ⟨hrim, hcard, hmaya⟩, fun μ' ⟨_, _, hmaya'⟩ ↦
    mayaOfYoungDiagram_injective (hmaya'.trans hmaya.symm)⟩

/-- Explicit bijection between rim-hook extensions `μ` of `ν` of size `r > 0`
(`μ.IsRimHook ν ∧ μ.card = ν.card + r`) and occupied sites `src : ℤ` of `mayaOfYoungDiagram ν`
whose shifted site `src - r` is unoccupied in `mayaOfYoungDiagram ν`. -/
noncomputable def rimHookMayaHopEquiv (ν : YoungDiagram) {r : ℕ} (hr : 0 < r) :
    { μ : YoungDiagram // μ.IsRimHook ν ∧ μ.card = ν.card + r } ≃
      { src : ℤ // (mayaOfYoungDiagram ν).occ src = true ∧
        (mayaOfYoungDiagram ν).occ (src - r) = false } where
  toFun μ :=
    let b := (μ.val.rimHookRows ν).max' μ.property.1.rimHookRows_nonempty
    have hp :=
      mayaOfYoungDiagram_of_isRimHook μ.property.1
      (rimHookRows_eq_Icc_min_max μ.property.1) μ.property.2
    ⟨(b : ℤ) - (ν.rowLen b : ℤ), hp.2.1, hp.2.2.1⟩
  invFun s :=
    ⟨(exists_isRimHook_of_maya_hop ν s.property.1 s.property.2).choose,
      (exists_isRimHook_of_maya_hop ν s.property.1 s.property.2).choose_spec.1.1,
      (exists_isRimHook_of_maya_hop ν s.property.1 s.property.2).choose_spec.1.2.1⟩
  left_inv μ := by
    ext1
    have hp :=
      mayaOfYoungDiagram_of_isRimHook μ.property.1
      (rimHookRows_eq_Icc_min_max μ.property.1) μ.property.2
    have hsp := (exists_isRimHook_of_maya_hop ν hp.2.1 hp.2.2.1).choose_spec.1.2.2
    exact mayaOfYoungDiagram_injective (hsp.trans hp.2.2.2.1.symm)
  right_inv s := by
    ext1
    have hsp := (exists_isRimHook_of_maya_hop ν s.property.1 s.property.2).choose_spec.1
    have hp := mayaOfYoungDiagram_of_isRimHook hsp.1 (rimHookRows_eq_Icc_min_max hsp.1) hsp.2.1
    set src' : ℤ := _
    have heq : ((mayaOfYoungDiagram ν).eraseSite src').insertSite (src' - r) =
        ((mayaOfYoungDiagram ν).eraseSite s.val).insertSite (s.val - r) :=
      hp.2.2.2.1.symm.trans hsp.2.2
    by_contra hne
    have hocc : (((mayaOfYoungDiagram ν).eraseSite src').insertSite (src' - r)).occ src' =
        false := by
      rw [MayaState.occ_insertSite_of_ne _ (by omega : src' ≠ src' - r),
        MayaState.occ_eraseSite_self]
    rw [heq] at hocc
    by_cases h1 : src' = s.val - r
    · rw [h1, MayaState.occ_insertSite_self] at hocc; exact Bool.noConfusion hocc
    · rw [MayaState.occ_insertSite_of_ne _ h1, MayaState.occ_eraseSite_of_ne _ hne,
        hp.2.1] at hocc
      exact Bool.noConfusion hocc

@[simp, grind =]
lemma rimHookMayaHopEquiv_apply_coe (ν : YoungDiagram) {r : ℕ} (hr : 0 < r)
    (μ : { μ : YoungDiagram // μ.IsRimHook ν ∧ μ.card = ν.card + r }) :
    (rimHookMayaHopEquiv ν hr μ : ℤ) =
      (((μ.val.rimHookRows ν).max' μ.property.1.rimHookRows_nonempty : ℕ) : ℤ) -
        (ν.rowLen ((μ.val.rimHookRows ν).max' μ.property.1.rimHookRows_nonempty) : ℤ) := rfl

@[simp, grind =]
theorem mayaOfYoungDiagram_rimHookMayaHopEquiv_symm (ν : YoungDiagram) {r : ℕ} (hr : 0 < r)
    (s : { src : ℤ // (mayaOfYoungDiagram ν).occ src = true ∧
      (mayaOfYoungDiagram ν).occ (src - r) = false }) :
    mayaOfYoungDiagram ((rimHookMayaHopEquiv ν hr).symm s).val =
      ((mayaOfYoungDiagram ν).eraseSite s.val).insertSite (s.val - r) :=
  (exists_isRimHook_of_maya_hop ν s.property.1 s.property.2).choose_spec.1.2.2

/-- Image under `mayaOfYoungDiagram` of a rim-hook addition `μ / ν` of size `r > 0`, expressed
via the single-fermion hop `(rimHookMayaHopEquiv ν hr μ).1` to
`(rimHookMayaHopEquiv ν hr μ).1 - r`. -/
theorem mayaOfYoungDiagram_rimHookMayaHopEquiv (ν : YoungDiagram) {r : ℕ} (hr : 0 < r)
    (μ : { μ : YoungDiagram // μ.IsRimHook ν ∧ μ.card = ν.card + r }) :
    mayaOfYoungDiagram μ.val =
      ((mayaOfYoungDiagram ν).eraseSite (rimHookMayaHopEquiv ν hr μ).val).insertSite
        ((rimHookMayaHopEquiv ν hr μ).val - r) := by
  have h := mayaOfYoungDiagram_rimHookMayaHopEquiv_symm ν hr (rimHookMayaHopEquiv ν hr μ)
  rwa [Equiv.symm_apply_apply] at h

/-- Fermionic hop sign matching: for any rim hook `μ / ν` of size `r > 0`, the parity sign
of annihilating `src = (rimHookMayaHopEquiv ν hr μ).1` and creating `src - r` equals
`(-1 : ℤ) ^ (μ.1.rimHookHeight ν)`. -/
theorem rimHookMayaHopEquiv_fermion_sign (ν : YoungDiagram) {r : ℕ} (hr : 0 < r)
    (μ : { μ : YoungDiagram // μ.IsRimHook ν ∧ μ.card = ν.card + r }) :
    (-1 : ℤ) ^ ((mayaOfYoungDiagram ν).countLt (rimHookMayaHopEquiv ν hr μ).val +
        ((mayaOfYoungDiagram ν).eraseSite (rimHookMayaHopEquiv ν hr μ).val).countLt
          ((rimHookMayaHopEquiv ν hr μ).val - r)) =
      (-1 : ℤ) ^ (μ.val.rimHookHeight ν) := by
  have hsub := (mayaOfYoungDiagram_of_isRimHook μ.property.1
    (rimHookRows_eq_Icc_min_max μ.property.1) μ.property.2).2.2.2.2
  rw [← rimHookMayaHopEquiv_apply_coe ν hr μ] at hsub
  set src : ℤ := (rimHookMayaHopEquiv ν hr μ : ℤ)
  change (-1 : ℤ) ^ ((mayaOfYoungDiagram ν).countLt src +
      ((mayaOfYoungDiagram ν).eraseSite src).countLt (src - r)) = _
  rw [MayaState.countLt_eraseSite_of_le _ (by omega : src - r ≤ src)]
  have hle : (mayaOfYoungDiagram ν).countLt (src - r) ≤ (mayaOfYoungDiagram ν).countLt src :=
    (mayaOfYoungDiagram ν).countLt_mono (by omega)
  have hheight : (mayaOfYoungDiagram ν).countLt src =
      (mayaOfYoungDiagram ν).countLt (src - r) + μ.val.rimHookHeight ν := by omega
  rw [hheight, show (mayaOfYoungDiagram ν).countLt (src - r) + μ.val.rimHookHeight ν +
      (mayaOfYoungDiagram ν).countLt (src - r) =
      2 * (mayaOfYoungDiagram ν).countLt (src - r) + μ.val.rimHookHeight ν by ring,
    pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

/-! ### Fermionic Fock space and Canonical Anticommutation Relations (CAR) -/

/-- Fermionic Fock space over `R`: finitely supported `R`-linear combinations of Maya states. -/
abbrev FermionFock (R : Type*) [Zero R] := MayaState →₀ R

/-- Standard basis vector `Finsupp.single S 1` of `FermionFock R` attached to `S : MayaState`. -/
noncomputable def fermBasis (R : Type*) [Semiring R] (S : MayaState) : FermionFock R :=
  Finsupp.single S (1 : R)

/-- Definitional unfolding of `fermBasis`. -/
lemma fermBasis_def (R : Type*) [Semiring R] (S : MayaState) :
    fermBasis R S = Finsupp.single S (1 : R) := rfl

/-- Dirac-sea vacuum vector `Finsupp.single MayaState.vacuum 1` in `FermionFock R`. -/
noncomputable def fermVacuum (R : Type*) [Semiring R] : FermionFock R :=
  Finsupp.single MayaState.vacuum (1 : R)

/-- Definitional unfolding of `fermVacuum`. -/
lemma fermVacuum_def (R : Type*) [Semiring R] :
    fermVacuum R = Finsupp.single MayaState.vacuum (1 : R) := rfl

private lemma fermEnd_ext {R : Type*} [CommRing R] {f g : Module.End R (FermionFock R)}
    (h : ∀ S : MayaState, f (Finsupp.single S 1) = g (Finsupp.single S 1)) : f = g :=
  Finsupp.lhom_ext fun S c ↦ by
    rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, h S]

/-- Fermionic creation operator $\psi_n$ at site `n : ℤ`: maps `Finsupp.single S 1` to
`((-1 : R) ^ S.countLt n) • Finsupp.single (S.insertSite n) 1` when `S.occ n = false`, and `0`
otherwise. -/
noncomputable def fermCreate (R : Type*) [CommRing R] (n : ℤ) : Module.End R (FermionFock R) :=
  Finsupp.linearCombination R fun S : MayaState ↦
    if S.occ n = false then ((-1 : R) ^ S.countLt n) • Finsupp.single (S.insertSite n) 1 else 0

/-- Definitional unfolding of `fermCreate`. -/
lemma fermCreate_def (R : Type*) [CommRing R] (n : ℤ) :
    fermCreate R n = Finsupp.linearCombination R fun S : MayaState ↦
      if S.occ n = false then ((-1 : R) ^ S.countLt n) • Finsupp.single (S.insertSite n) 1
      else 0 := rfl

@[simp, grind =]
lemma fermCreate_single (R : Type*) [CommRing R] (n : ℤ) (S : MayaState) (c : R) :
    fermCreate R n (Finsupp.single S c) =
      if S.occ n = false then ((-1 : R) ^ S.countLt n) • Finsupp.single (S.insertSite n) c
      else 0 := by
  rw [fermCreate_def, Finsupp.linearCombination_single]
  split_ifs
  · rw [smul_comm, Finsupp.smul_single, smul_eq_mul, mul_one]
  · exact smul_zero c

/-- Fermionic annihilation operator $\psi_n^*$ at site `n : ℤ`: maps `Finsupp.single S 1` to
`((-1 : R) ^ S.countLt n) • Finsupp.single (S.eraseSite n) 1` when `S.occ n = true`, and `0`
otherwise. -/
noncomputable def fermAnnih (R : Type*) [CommRing R] (n : ℤ) : Module.End R (FermionFock R) :=
  Finsupp.linearCombination R fun S : MayaState ↦
    if S.occ n = true then ((-1 : R) ^ S.countLt n) • Finsupp.single (S.eraseSite n) 1 else 0

/-- Definitional unfolding of `fermAnnih`. -/
lemma fermAnnih_def (R : Type*) [CommRing R] (n : ℤ) :
    fermAnnih R n = Finsupp.linearCombination R fun S : MayaState ↦
      if S.occ n = true then ((-1 : R) ^ S.countLt n) • Finsupp.single (S.eraseSite n) 1
      else 0 := rfl

@[simp, grind =]
lemma fermAnnih_single (R : Type*) [CommRing R] (n : ℤ) (S : MayaState) (c : R) :
    fermAnnih R n (Finsupp.single S c) =
      if S.occ n = true then ((-1 : R) ^ S.countLt n) • Finsupp.single (S.eraseSite n) c
      else 0 := by
  rw [fermAnnih_def, Finsupp.linearCombination_single]
  split_ifs
  · rw [smul_comm, Finsupp.smul_single, smul_eq_mul, mul_one]
  · exact smul_zero c

private lemma countLt_pos_of_occ_lt (S : MayaState) {m n : ℤ} (hmn : m < n)
    (hm : S.occ m = true) : 1 ≤ S.countLt n := by
  have hsub := S.countLt_add_card_filter_Ico hmn.le
  have hmem : m ∈ (Finset.Ico m n).filter (fun x ↦ S.occ x = true) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hmn⟩, hm⟩
  have hpos := Finset.card_pos.mpr ⟨m, hmem⟩
  omega

private lemma neg_one_pow_add_sub_one_eq_zero {R : Type*} [CommRing R] (a b : ℕ) (hb : 1 ≤ b) :
    (-1 : R) ^ (a + b) + (-1 : R) ^ (a + (b - 1)) = 0 := by
  conv_lhs => arg 1; rw [← Nat.sub_add_cancel hb, ← add_assoc, pow_succ]
  ring

private lemma fermCreate_mul_fermCreate_add_lt (R : Type*) [CommRing R] {m n : ℤ} (hmn : m < n)
    (S : MayaState) :
    (fermCreate R m * fermCreate R n + fermCreate R n * fermCreate R m) (Finsupp.single S 1) =
      0 := by
  simp only [LinearMap.add_apply, mul_apply_eq_comp, fermCreate_single]
  cases hm : S.occ m <;> cases hn : S.occ n
  · simp only [Bool.false_eq_true, ↓reduceIte, map_smul, fermCreate_single,
      MayaState.occ_insertSite_of_ne _ hmn.ne, MayaState.occ_insertSite_of_ne _ hmn.ne', hm, hn,
      MayaState.countLt_insertSite_of_le _ hmn.le, MayaState.countLt_insertSite_of_gt _ hmn,
      MayaState.insertSite_comm S n m, smul_smul, ← pow_add, ← add_smul]
    rw [add_comm (S.countLt n) (S.countLt m), ← add_assoc, pow_succ,
      show (-1 : R) ^ (S.countLt m + S.countLt n) +
        (-1 : R) ^ (S.countLt m + S.countLt n) * (-1) = 0 by ring, zero_smul]
  · simp [MayaState.occ_insertSite_of_ne _ hmn.ne', hn]
  · simp [MayaState.occ_insertSite_of_ne _ hmn.ne, hm]
  · simp

/-- Canonical anticommutation relation $\psi_m \psi_n + \psi_n \psi_m = 0$ for creation
operators. -/
theorem fermCreate_mul_fermCreate_add (R : Type*) [CommRing R] (m n : ℤ) :
    fermCreate R m * fermCreate R n + fermCreate R n * fermCreate R m = 0 := by
  refine fermEnd_ext fun S ↦ ?_
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · exact fermCreate_mul_fermCreate_add_lt R hmn S
  · simp only [LinearMap.add_apply, mul_apply_eq_comp, fermCreate_single, LinearMap.zero_apply]
    cases h : S.occ m <;> simp
  · rw [add_comm]; exact fermCreate_mul_fermCreate_add_lt R hnm S

/-- Pauli exclusion for creation operators: $\psi_n^2 = 0$. -/
@[simp, grind =]
theorem fermCreate_sq (R : Type*) [CommRing R] (n : ℤ) : fermCreate R n ^ 2 = 0 :=
  fermEnd_ext fun S ↦ by
    rw [sq, mul_apply_eq_comp, fermCreate_single, LinearMap.zero_apply]; cases h : S.occ n <;> simp

private lemma fermAnnih_mul_fermAnnih_add_lt (R : Type*) [CommRing R] {m n : ℤ} (hmn : m < n)
    (S : MayaState) :
    (fermAnnih R m * fermAnnih R n + fermAnnih R n * fermAnnih R m) (Finsupp.single S 1) = 0 := by
  simp only [LinearMap.add_apply, mul_apply_eq_comp, fermAnnih_single]
  cases hm : S.occ m <;> cases hn : S.occ n
  · simp
  · simp [MayaState.occ_eraseSite_of_ne _ hmn.ne, hm]
  · simp [MayaState.occ_eraseSite_of_ne _ hmn.ne', hn]
  · have hc_ge := countLt_pos_of_occ_lt S hmn hm
    simp only [↓reduceIte, map_smul, fermAnnih_single, MayaState.occ_eraseSite_of_ne _ hmn.ne,
      MayaState.occ_eraseSite_of_ne _ hmn.ne', hm, hn,
      MayaState.countLt_eraseSite_of_le _ hmn.le, MayaState.countLt_eraseSite_of_gt _ hmn,
      MayaState.eraseSite_comm S n m, smul_smul, ← pow_add, ← add_smul]
    rw [add_comm (S.countLt n) (S.countLt m),
      neg_one_pow_add_sub_one_eq_zero (S.countLt m) (S.countLt n) hc_ge, zero_smul]

/-- Canonical anticommutation relation $\psi_m^* \psi_n^* + \psi_n^* \psi_m^* = 0$ for
annihilation operators. -/
theorem fermAnnih_mul_fermAnnih_add (R : Type*) [CommRing R] (m n : ℤ) :
    fermAnnih R m * fermAnnih R n + fermAnnih R n * fermAnnih R m = 0 := by
  refine fermEnd_ext fun S ↦ ?_
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · exact fermAnnih_mul_fermAnnih_add_lt R hmn S
  · simp only [LinearMap.add_apply, mul_apply_eq_comp, fermAnnih_single, LinearMap.zero_apply]
    cases h : S.occ m <;> simp
  · rw [add_comm]; exact fermAnnih_mul_fermAnnih_add_lt R hnm S

/-- Pauli exclusion for annihilation operators: $(\psi_n^*)^2 = 0$. -/
@[simp, grind =]
theorem fermAnnih_sq (R : Type*) [CommRing R] (n : ℤ) : fermAnnih R n ^ 2 = 0 :=
  fermEnd_ext fun S ↦ by
    rw [sq, mul_apply_eq_comp, fermAnnih_single, LinearMap.zero_apply]; cases h : S.occ n <;> simp

/-- Canonical anticommutation relation $\psi_m \psi_n^* + \psi_n^* \psi_m = \delta_{m,n} \cdot 1$
between creation and annihilation operators. -/
theorem fermCreate_mul_fermAnnih_add (R : Type*) [CommRing R] (m n : ℤ) :
    fermCreate R m * fermAnnih R n + fermAnnih R n * fermCreate R m = if m = n then 1 else 0 := by
  refine fermEnd_ext fun S ↦ ?_
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte, one_apply_eq_self, LinearMap.add_apply, mul_apply_eq_comp,
      fermAnnih_single, fermCreate_single]
    cases h : S.occ m <;>
      simp [MayaState.countLt_insertSite_of_le, MayaState.countLt_eraseSite_of_le,
        MayaState.eraseSite_insertSite_of_occ_eq_false, MayaState.insertSite_eraseSite_of_occ, h,
        ← pow_add, ← two_mul, pow_mul]
  · simp only [hmn, ↓reduceIte, LinearMap.zero_apply, LinearMap.add_apply, mul_apply_eq_comp,
      fermAnnih_single, fermCreate_single]
    cases hm : S.occ m <;> cases hn : S.occ n
    · simp [MayaState.occ_insertSite_of_ne _ (Ne.symm hmn), hn]
    · simp only [↓reduceIte, map_smul, fermCreate_single, fermAnnih_single,
        MayaState.occ_eraseSite_of_ne _ hmn, MayaState.occ_insertSite_of_ne _ (Ne.symm hmn),
        hm, hn, MayaState.insertSite_eraseSite_comm S (Ne.symm hmn), smul_smul, ← pow_add,
        ← add_smul]
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · rw [MayaState.countLt_eraseSite_of_le _ hlt.le, MayaState.countLt_insertSite_of_gt _ hlt,
          ite_eq_right (by simp [hm]), add_comm (S.countLt n) (S.countLt m), ← add_assoc, pow_succ,
          show (-1 : R) ^ (S.countLt m + S.countLt n) +
            (-1 : R) ^ (S.countLt m + S.countLt n) * (-1) = 0 by ring, zero_smul]
      · rw [MayaState.countLt_eraseSite_of_gt _ hgt, ite_eq_left hn,
          MayaState.countLt_insertSite_of_le _ hgt.le, add_comm (S.countLt m) (S.countLt n),
          add_comm ((-1 : R) ^ _),
          neg_one_pow_add_sub_one_eq_zero _ _ (countLt_pos_of_occ_lt S hgt hn), zero_smul]
    · simp
    · simp [MayaState.occ_eraseSite_of_ne _ hmn, hm]

/-! ### Normal ordering, current modes, rim-hook action, and Heisenberg commutator -/

/-- Normal-ordered fermion pair $:\!\psi_m \psi_n^*\!:$ relative to `MayaState.vacuum`:
equals $-\psi_n^* \psi_m$ when $m = n \ge 0$ and $\psi_m \psi_n^*$ otherwise. -/
noncomputable def fermNormalPair (R : Type*) [CommRing R] (m n : ℤ) :
    Module.End R (FermionFock R) :=
  if m = n ∧ 0 ≤ n then -(fermAnnih R n * fermCreate R m) else fermCreate R m * fermAnnih R n

/-- Definitional unfolding of `fermNormalPair`. -/
lemma fermNormalPair_def (R : Type*) [CommRing R] (m n : ℤ) :
    fermNormalPair R m n =
      if m = n ∧ 0 ≤ n then -(fermAnnih R n * fermCreate R m)
      else fermCreate R m * fermAnnih R n := rfl

/-- CAR relation expressing `fermNormalPair R m n` as `fermCreate R m * fermAnnih R n` minus the
Dirac-sea vacuum subtraction `(if m = n ∧ 0 ≤ n then 1 else 0)`. -/
theorem fermNormalPair_eq_sub (R : Type*) [CommRing R] (m n : ℤ) :
    fermNormalPair R m n =
      fermCreate R m * fermAnnih R n - if m = n ∧ 0 ≤ n then 1 else 0 := by
  rw [fermNormalPair_def]; split_ifs with h
  · rcases h with ⟨rfl, _⟩
    have hcar := fermCreate_mul_fermAnnih_add R m m
    rw [ite_eq_left rfl] at hcar; rw [← hcar, sub_add_eq_sub_sub, sub_self, zero_sub]
  · rw [sub_zero]

@[simp, grind =]
lemma fermNormalPair_diag_vacuum (R : Type*) [CommRing R] (n : ℤ) :
    fermNormalPair R n n (fermVacuum R) = 0 := by
  rw [fermNormalPair_def, fermVacuum_def]; split_ifs with h
  · simp [mul_apply_eq_comp, show 0 ≤ n from h.2]
  · simp [mul_apply_eq_comp, show ¬ 0 ≤ n from fun h0 ↦ h ⟨rfl, h0⟩]

private lemma fermNormalPair_shift_single_eq_zero_of_outside (R : Type*) [CommRing R]
    (S : MayaState) (k n : ℤ) (c : R)
    (hout : n < -(mayaBound S : ℤ) ∨ ((mayaBound S : ℤ) ≤ n ∧ (mayaBound S : ℤ) ≤ n + k)) :
    fermNormalPair R (n + k) n (Finsupp.single S c) = 0 := by
  rcases hout with hn | ⟨hn, hnk⟩
  · rw [fermNormalPair_def, ite_eq_right (by omega), mul_apply_eq_comp, fermAnnih_single,
      ite_eq_right (by rw [occ_eq_false_of_lt_neg_mayaBound S hn]; decide), map_zero]
  · rw [fermNormalPair_def]; split_ifs with h
    · rw [LinearMap.neg_apply, mul_apply_eq_comp, fermCreate_single,
        ite_eq_right (by rw [occ_eq_true_of_mayaBound_le S hnk]; decide), map_zero, neg_zero]
    · have hk0 : n + k ≠ n := fun heq ↦ h ⟨heq, by omega⟩
      rw [mul_apply_eq_comp, fermAnnih_single]; split_ifs
      · rw [map_smul, fermCreate_single, MayaState.occ_eraseSite_of_ne _ hk0,
          ite_eq_right (by rw [occ_eq_true_of_mayaBound_le S hnk]; decide), smul_zero]
      · exact map_zero _

/-- Fermionic current mode $J_k = \sum_{n \in \mathbb{Z}} :\!\psi_{n+k}\psi_n^*\!:$ acting on
`FermionFock R`. -/
noncomputable def fermJ (R : Type*) [CommRing R] (k : ℤ) : Module.End R (FermionFock R) :=
  Finsupp.linearCombination R fun S : MayaState ↦
    ∑ n ∈ Finset.Ico (-((mayaBound S + k.natAbs : ℕ) : ℤ)) ((mayaBound S + k.natAbs : ℕ) : ℤ),
      fermNormalPair R (n + k) n (Finsupp.single S 1)

/-- Definitional unfolding of `fermJ`. -/
lemma fermJ_def (R : Type*) [CommRing R] (k : ℤ) :
    fermJ R k = Finsupp.linearCombination R fun S : MayaState ↦
      ∑ n ∈ Finset.Ico (-((mayaBound S + k.natAbs : ℕ) : ℤ)) ((mayaBound S + k.natAbs : ℕ) : ℤ),
        fermNormalPair R (n + k) n (Finsupp.single S 1) := rfl

/-- Window-independence of `fermJ`: for every `a ≤ -(mayaBound S : ℤ)` and
`b ≥ max (mayaBound S : ℤ) ((mayaBound S : ℤ) - k)`, `fermJ R k (Finsupp.single S c)` equals
the sum over `Finset.Ico a b`. -/
theorem fermJ_single_eq_sum_Ico (R : Type*) [CommRing R] (k : ℤ) (S : MayaState) (c : R)
    {a b : ℤ} (ha : a ≤ -(mayaBound S : ℤ)) (hb1 : (mayaBound S : ℤ) ≤ b)
    (hb2 : (mayaBound S : ℤ) ≤ b + k) :
    fermJ R k (Finsupp.single S c) =
      ∑ n ∈ Finset.Ico a b, fermNormalPair R (n + k) n (Finsupp.single S c) := by
  rw [fermJ_def, Finsupp.linearCombination_single, Finset.smul_sum]
  simp_rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  let B := mayaBound S + k.natAbs
  rw [Finset.sum_subset (Finset.Ico_subset_Ico (min_le_right a (-(B : ℤ))) (le_max_right b B))
      fun n _ hnot ↦ fermNormalPair_shift_single_eq_zero_of_outside R S k n c
        (by rw [Finset.mem_Ico] at hnot; omega),
    Finset.sum_subset (Finset.Ico_subset_Ico (min_le_left a (-(B : ℤ))) (le_max_left b B))
      fun n _ hnot ↦ fermNormalPair_shift_single_eq_zero_of_outside R S k n c
        (by rw [Finset.mem_Ico] at hnot; omega)]

private def mayaHopFinset (S : MayaState) (r : ℕ) : Finset ℤ :=
  (Finset.Ico (-(mayaBound S : ℤ)) ((mayaBound S : ℤ) + r)).filter
    fun src ↦ S.occ src = true ∧ S.occ (src - r) = false

private lemma mem_mayaHopFinset_iff (S : MayaState) (r : ℕ) (src : ℤ) :
    src ∈ mayaHopFinset S r ↔ S.occ src = true ∧ S.occ (src - r) = false := by
  simp only [mayaHopFinset, Finset.mem_filter, Finset.mem_Ico, and_iff_right_iff_imp]
  rintro ⟨hsrc, hdst⟩
  refine ⟨by_contra fun hlt ↦ Bool.noConfusion
      (hsrc.symm.trans (occ_eq_false_of_lt_neg_mayaBound S (not_le.mp hlt))),
    by_contra fun hge ↦ Bool.noConfusion
      (hdst.symm.trans (occ_eq_true_of_mayaBound_le S (by have := not_lt.mp hge; omega)))⟩

/-- Finiteness of the set of rim-hook extensions `μ` of `ν` of fixed size `ν.card + r`. -/
lemma finite_rimHookAdd (ν : YoungDiagram) (r : ℕ) :
    Finite { μ : YoungDiagram // μ.IsRimHook ν ∧ μ.card = ν.card + r } := by
  by_cases hr : 0 < r
  · exact Finite.of_equiv ↥(mayaHopFinset (mayaOfYoungDiagram ν) r)
      ((Equiv.subtypeEquivRight fun src ↦
        mem_mayaHopFinset_iff (mayaOfYoungDiagram ν) r src).trans
          (rimHookMayaHopEquiv ν hr).symm)
  · exact @Fintype.finite _ (@Fintype.ofIsEmpty _ ⟨fun μ ↦ by have := μ.property.1.card_lt; omega⟩)

/-- Canonical `Fintype` instance on rim-hook extensions `μ` of `ν` of fixed size `ν.card + r`. -/
noncomputable instance instFintypeRimHookAdd (ν : YoungDiagram) (r : ℕ) :
    Fintype { μ : YoungDiagram // μ.IsRimHook ν ∧ μ.card = ν.card + r } :=
  @Fintype.ofFinite _ (finite_rimHookAdd ν r)

/-- **Murnaghan–Nakayama / boson–fermion rim-hook action**: for `0 < r`, applying the current mode
`fermJ R (-(r : ℤ))` to `Finsupp.single (mayaOfYoungDiagram ν) 1` yields the signed sum over all
rim-hook extensions `μ` of `ν` of size `r`, weighted by `(-1) ^ (μ.1.rimHookHeight ν)`. -/
theorem fermJ_neg_mayaOfYoungDiagram (R : Type*) [CommRing R] (ν : YoungDiagram) {r : ℕ}
    (hr : 0 < r) :
    fermJ R (-(r : ℤ)) (Finsupp.single (mayaOfYoungDiagram ν) 1) =
      ∑ μ : { μ : YoungDiagram // μ.IsRimHook ν ∧ μ.card = ν.card + r },
        ((-1 : R) ^ (μ.val.rimHookHeight ν)) • Finsupp.single (mayaOfYoungDiagram μ.val) 1 := by
  let S := mayaOfYoungDiagram ν
  rw [fermJ_single_eq_sum_Ico R (-(r : ℤ)) S 1
    (a := -(mayaBound S : ℤ)) (b := (mayaBound S : ℤ) + r) le_rfl (by omega) (by omega)]
  have hterm : ∀ n : ℤ, fermNormalPair R (n + -(r : ℤ)) n (Finsupp.single S 1) =
      if S.occ n = true ∧ S.occ (n - r) = false then
        ((-1 : R) ^ (S.countLt n + (S.eraseSite n).countLt (n - r))) •
          Finsupp.single ((S.eraseSite n).insertSite (n - r)) 1
      else 0 := fun n ↦ by
    have hne : n - (r : ℤ) ≠ n := by omega
    rw [← sub_eq_add_neg, fermNormalPair_def, ite_eq_right (by omega), mul_apply_eq_comp,
      fermAnnih_single]
    by_cases hocc : S.occ n = true <;> by_cases hdst : S.occ (n - r) = false
    · rw [ite_eq_left hocc, ite_eq_left ⟨hocc, hdst⟩, map_smul, fermCreate_single,
        MayaState.occ_eraseSite_of_ne _ hne, ite_eq_left hdst, smul_smul, ← pow_add]
    · simp [hocc, hdst, MayaState.occ_eraseSite_of_ne _ hne]
    · simp [hocc]
    · simp [hocc]
  simp_rw [hterm, ← Finset.sum_filter]
  change ∑ x ∈ mayaHopFinset S r, _ = _
  rw [← Finset.sum_coe_sort (mayaHopFinset S r)]
  let e := (rimHookMayaHopEquiv ν hr).trans
    (Equiv.subtypeEquivRight fun src ↦ (mem_mayaHopFinset_iff S r src).symm)
  refine Fintype.sum_equiv e.symm _ _ fun s ↦ ?_
  let μ := e.symm s
  have hsrc : (rimHookMayaHopEquiv ν hr μ).val = s.val :=
    congrArg Subtype.val (e.apply_symm_apply s)
  have hsign := congrArg (Int.cast (R := R)) (rimHookMayaHopEquiv_fermion_sign ν hr μ)
  simp only [Int.cast_pow, Int.cast_neg, Int.cast_one] at hsign
  dsimp only [S]; rw [mayaOfYoungDiagram_rimHookMayaHopEquiv ν hr μ, ← hsign, hsrc]

private lemma lie_fermCreate_mul_fermAnnih (R : Type*) [CommRing R] (a b c d : ℤ) :
    ⁅fermCreate R a * fermAnnih R b, fermCreate R c * fermAnnih R d⁆ =
      (if b = c then fermCreate R a * fermAnnih R d else 0) -
        (if a = d then fermCreate R c * fermAnnih R b else 0) := by
  let A := fermCreate R a; let B := fermAnnih R b
  let C := fermCreate R c; let D := fermAnnih R d
  have hBC : B * C = (if b = c then 1 else 0) - C * B := by
    simpa only [@eq_comm _ c b] using eq_sub_of_add_eq' (fermCreate_mul_fermAnnih_add R c b)
  have hAD : A * D = (if a = d then 1 else 0) - D * A :=
    eq_sub_of_add_eq (fermCreate_mul_fermAnnih_add R a d)
  have hAC : A * C = -(C * A) := eq_neg_of_add_eq_zero_left (fermCreate_mul_fermCreate_add R a c)
  have hBD : B * D = -(D * B) := eq_neg_of_add_eq_zero_left (fermAnnih_mul_fermAnnih_add R b d)
  have hmid : A * (C * B * D) = C * (A * D) * B := by
    rw [show A * (C * B * D) = (A * C) * (B * D) by simp only [mul_assoc], hAC, hBD, neg_mul_neg]
    simp only [mul_assoc]
  have hCAD : C * (A * D) * B = (if a = d then C * B else 0) - C * D * (A * B) := by
    rw [hAD]; split_ifs <;> simp [sub_mul, mul_sub, mul_assoc]
  have hBAD : A * ((if b = c then (1 : Module.End R (FermionFock R)) else 0) * D) =
      if b = c then A * D else 0 := by split_ifs <;> simp
  change (A * B) * (C * D) - (C * D) * (A * B) = _
  rw [mul_assoc A B (C * D), ← mul_assoc B C D, hBC, sub_mul, mul_sub, hmid, hCAD, hBAD,
    sub_sub_eq_add_sub, add_sub_right_comm, add_sub_cancel_right]

private lemma lie_fermNormalPair (R : Type*) [CommRing R] (a b c d : ℤ) :
    ⁅fermNormalPair R a b, fermNormalPair R c d⁆ =
      (if b = c then fermNormalPair R a d + (if a = d ∧ 0 ≤ d then 1 else 0) else 0) -
        (if a = d then fermNormalPair R c b + (if c = b ∧ 0 ≤ b then 1 else 0) else 0) := by
  rw [fermNormalPair_eq_sub R a b, fermNormalPair_eq_sub R c d,
    fermNormalPair_eq_sub R a d, fermNormalPair_eq_sub R c b]
  have h1 (X Y : Module.End R (FermionFock R)) : ⁅X - 1, Y⁆ = ⁅X, Y⁆ := by
    rw [Ring.lie_def, Ring.lie_def, sub_mul, mul_sub, one_mul, mul_one, sub_sub_sub_cancel_right]
  have h2 (X Y : Module.End R (FermionFock R)) : ⁅X, Y - 1⁆ = ⁅X, Y⁆ := by
    rw [Ring.lie_def, Ring.lie_def, mul_sub, sub_mul, mul_one, one_mul, sub_sub_sub_cancel_right]
  have hsub (X Y : Module.End R (FermionFock R)) (p q : Prop) [Decidable p] [Decidable q] :
      ⁅X - if p then (1 : Module.End R (FermionFock R)) else 0,
        Y - if q then (1 : Module.End R (FermionFock R)) else 0⁆ = ⁅X, Y⁆ := by
    by_cases hp : p <;> by_cases hq : q <;> simp only [hp, hq, ↓reduceIte, sub_zero, h1, h2]
  rw [hsub, lie_fermCreate_mul_fermAnnih]; simp only [sub_add_cancel]

private lemma fermJ_apply_eq_sum_Ico {R : Type*} [CommRing R] (j : ℤ) (x : FermionFock R)
    {a b : ℤ} (ha : ∀ S ∈ x.support, a ≤ -(mayaBound S : ℤ))
    (hb : ∀ S ∈ x.support, (mayaBound S : ℤ) ≤ b ∧ (mayaBound S : ℤ) ≤ b + j) :
    fermJ R j x = ∑ n ∈ Finset.Ico a b, fermNormalPair R (n + j) n x := by
  conv_lhs => rw [← Finsupp.sum_single x]
  rw [Finsupp.sum, map_sum,
    Finset.sum_congr rfl fun S hS ↦ fermJ_single_eq_sum_Ico R j S (x S) (ha S hS) (hb S hS).1
      (hb S hS).2, Finset.sum_comm]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [← map_sum, ← Finsupp.sum, Finsupp.sum_single]

private lemma heisenberg_central_sum (R : Type*) [CommRing R] (k : ℤ) {N : ℕ}
    (hN : k.natAbs < N) :
    (∑ j ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
        if j - k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ) ∧ 0 ≤ j then (1 : R) else 0) -
      (∑ i ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
        if i + k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ) ∧ 0 ≤ i then (1 : R) else 0) =
      (k : R) := by
  let I : Finset ℤ := Finset.Ico (-(N : ℤ)) (N : ℤ)
  have hsum_ico (a b : ℤ) (ha : -(N : ℤ) ≤ a) (hb : b ≤ N) (hab : a ≤ b) :
      (∑ x ∈ I, if x ∈ Finset.Ico a b then (1 : R) else 0) = ((b - a : ℤ) : R) := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.Ico_subset_Ico ha hb), Int.card_Ico,
      ← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hab)]
  have hcong (a₁ b₁ a₂ b₂ : ℤ)
      (h1 : ∀ x ∈ I, (x - k ∈ I ∧ 0 ≤ x ↔ x ∈ Finset.Ico a₁ b₁))
      (h2 : ∀ x ∈ I, (x + k ∈ I ∧ 0 ≤ x ↔ x ∈ Finset.Ico a₂ b₂))
      (ha₁ : -(N : ℤ) ≤ a₁) (hb₁ : b₁ ≤ N) (hab₁ : a₁ ≤ b₁)
      (ha₂ : -(N : ℤ) ≤ a₂) (hb₂ : b₂ ≤ N) (hab₂ : a₂ ≤ b₂)
      (hdiff : ((b₁ - a₁ : ℤ) : R) - ((b₂ - a₂ : ℤ) : R) = (k : R)) :
      (∑ j ∈ I, if j - k ∈ I ∧ 0 ≤ j then (1 : R) else 0) -
        (∑ i ∈ I, if i + k ∈ I ∧ 0 ≤ i then (1 : R) else 0) = (k : R) := by
    rw [Finset.sum_congr rfl fun j hj ↦ if_congr (h1 j hj) rfl rfl,
      Finset.sum_congr rfl fun i hi ↦ if_congr (h2 i hi) rfl rfl,
      hsum_ico a₁ b₁ ha₁ hb₁ hab₁, hsum_ico a₂ b₂ ha₂ hb₂ hab₂, hdiff]
  rcases le_or_gt 0 k with hk | hk
  · exact hcong 0 N 0 (N - k) (fun j hj ↦ by simp only [I, Finset.mem_Ico] at hj ⊢; omega)
      (fun i hi ↦ by simp only [I, Finset.mem_Ico] at hi ⊢; omega)
      (by omega) le_rfl (by omega) (by omega) (by omega) (by omega) (by push_cast; ring)
  · exact hcong 0 (N + k) 0 N (fun j hj ↦ by simp only [I, Finset.mem_Ico] at hj ⊢; omega)
      (fun i hi ↦ by simp only [I, Finset.mem_Ico] at hi ⊢; omega)
      (by omega) (by omega) (by omega) (by omega) le_rfl (by omega) (by push_cast; ring)

/-- **Heisenberg commutation relation** for fermionic current modes:
`⁅fermJ R k, fermJ R m⁆ = if k + m = 0 then (k : R) • 1 else 0`. -/
theorem lie_fermJ (R : Type*) [CommRing R] (k m : ℤ) :
    ⁅fermJ R k, fermJ R m⁆ = if k + m = 0 then (k : R) • 1 else 0 := by
  refine fermEnd_ext fun S ↦ ?_
  let fk := fermJ R k (Finsupp.single S 1)
  let fm := fermJ R m (Finsupp.single S 1)
  let N : ℕ := max (mayaBound S) (max (fk.support.sup mayaBound) (fm.support.sup mayaBound)) +
    2 * k.natAbs + 2 * m.natAbs + 2
  let I : Finset ℤ := Finset.Ico (-(N : ℤ)) (N : ℤ)
  have hS_ico (x : ℤ) (hx : x.natAbs ≤ max k.natAbs m.natAbs) :
      fermJ R x (Finsupp.single S 1) = ∑ v ∈ I, fermNormalPair R (v + x) v (Finsupp.single S 1) :=
    fermJ_single_eq_sum_Ico R x S 1 (a := -(N : ℤ)) (b := (N : ℤ))
      (by omega) (by omega) (by omega)
  have happly (x : ℤ) (fy : FermionFock R) (hx : x.natAbs ≤ max k.natAbs m.natAbs)
      (hfy : ∀ S' ∈ fy.support,
        mayaBound S' ≤ max (fk.support.sup mayaBound) (fm.support.sup mayaBound)) :
      fermJ R x fy = ∑ u ∈ I, fermNormalPair R (u + x) u fy :=
    fermJ_apply_eq_sum_Ico x fy (a := -(N : ℤ)) (b := (N : ℤ))
      (fun S' hS' ↦ by have := hfy S' hS'; omega)
      (fun S' hS' ↦ by have := hfy S' hS'; constructor <;> omega)
  have hkm_apply : (fermJ R k * fermJ R m) (Finsupp.single S 1) =
      ∑ i ∈ I, ∑ j ∈ I, (fermNormalPair R (i + k) i * fermNormalPair R (j + m) j)
        (Finsupp.single S 1) := by
    rw [mul_apply_eq_comp]; change fermJ R k fm = _
    rw [happly k fm (le_max_left _ _) fun S' hS' ↦
      (Finset.le_sup (f := mayaBound) hS').trans (le_max_right _ _)]
    dsimp only [fm]; rw [hS_ico m (le_max_right _ _)]; simp_rw [map_sum]; rfl
  have hmk_apply : (fermJ R m * fermJ R k) (Finsupp.single S 1) =
      ∑ i ∈ I, ∑ j ∈ I, (fermNormalPair R (j + m) j * fermNormalPair R (i + k) i)
        (Finsupp.single S 1) := by
    rw [mul_apply_eq_comp]; change fermJ R m fk = _
    rw [happly m fk (le_max_right _ _) fun S' hS' ↦
      (Finset.le_sup (f := mayaBound) hS').trans (le_max_left _ _)]
    dsimp only [fk]; rw [hS_ico k (le_max_left _ _)]; simp_rw [map_sum]; rw [Finset.sum_comm]; rfl
  have hite (p q : Prop) [Decidable p] [Decidable q] (X : Module.End R (FermionFock R)) :
      (if p then X + (if q then (1 : Module.End R (FermionFock R)) else 0) else 0)
        (Finsupp.single S (1 : R)) = (if p then X (Finsupp.single S (1 : R)) else 0) +
          (if p ∧ q then (1 : R) else 0) • Finsupp.single S (1 : R) := by
    by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  have hsplit (i j : ℤ) :
      ⁅fermNormalPair R (i + k) i, fermNormalPair R (j + m) j⁆ (Finsupp.single S (1 : R)) =
        ((if i = j + m then fermNormalPair R (i + k) j (Finsupp.single S 1) else 0) -
          (if i + k = j then fermNormalPair R (j + m) i (Finsupp.single S 1) else 0)) +
        ((if i = j + m ∧ i + k = j ∧ 0 ≤ j then (1 : R) else 0) -
          (if i + k = j ∧ j + m = i ∧ 0 ≤ i then (1 : R) else 0)) •
          Finsupp.single S (1 : R) := by
    rw [lie_fermNormalPair, LinearMap.sub_apply, hite, hite, add_sub_add_comm, ← sub_smul]
  rw [Ring.lie_def, LinearMap.sub_apply, hkm_apply, hmk_apply, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← LinearMap.sub_apply, ← Ring.lie_def, hsplit,
    Finset.sum_add_distrib]
  have hop_zero : (∑ i ∈ I, ∑ j ∈ I,
      ((if i = j + m then fermNormalPair R (i + k) j (Finsupp.single S 1) else 0) -
        (if i + k = j then fermNormalPair R (j + m) i (Finsupp.single S 1) else 0))) = 0 := by
    simp only [Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := I) (t := I)
      (f := fun i j ↦ if i = j + m then fermNormalPair R (i + k) j (Finsupp.single S 1) else 0)]
    have h1 : ∀ j ∈ I,
        (∑ i ∈ I, if i = j + m then fermNormalPair R (i + k) j (Finsupp.single S 1) else 0) =
          if j + m ∈ I then fermNormalPair R (j + (k + m)) j (Finsupp.single S 1) else 0 :=
      fun j _ ↦ by rw [Finset.sum_ite_eq' I (j + m)]; split_ifs <;> simp [add_assoc, add_comm m k]
    have h2 : ∀ i ∈ I,
        (∑ j ∈ I, if i + k = j then fermNormalPair R (j + m) i (Finsupp.single S 1) else 0) =
          if i + k ∈ I then fermNormalPair R (i + (k + m)) i (Finsupp.single S 1) else 0 :=
      fun i _ ↦ by
        simp_rw [@eq_comm ℤ (i + k), Finset.sum_ite_eq' I (i + k)]
        split_ifs <;> simp [add_assoc]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
    let I₀ : Finset ℤ := Finset.Ico (-(mayaBound S + (k + m).natAbs + 1 : ℕ) : ℤ)
      ((mayaBound S + (k + m).natAbs + 1 : ℕ) : ℤ)
    have hwin (δ : ℤ) (hδ : δ.natAbs ≤ max k.natAbs m.natAbs) :
        ∑ x ∈ I, (if x + δ ∈ I then fermNormalPair R (x + (k + m)) x (Finsupp.single S 1)
          else 0) = ∑ x ∈ I₀, fermNormalPair R (x + (k + m)) x (Finsupp.single S 1) := by
      rw [← Finset.sum_subset (Finset.Ico_subset_Ico (by omega) (by omega) : I₀ ⊆ I)
        fun x hx hnot ↦ by
          rw [Finset.mem_Ico] at hx hnot; split_ifs
          · exact fermNormalPair_shift_single_eq_zero_of_outside R S (k + m) x 1 (by omega)
          · rfl]
      exact Finset.sum_congr rfl fun x hx ↦ by
        rw [Finset.mem_Ico] at hx; rw [ite_eq_left (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)]
    rw [hwin m (le_max_right _ _), hwin k (le_max_left _ _), sub_self]
  have hcent :
      (∑ i ∈ I, ∑ j ∈ I,
        ((if i = j + m ∧ i + k = j ∧ 0 ≤ j then (1 : R) else 0) -
          (if i + k = j ∧ j + m = i ∧ 0 ≤ i then (1 : R) else 0)) •
          Finsupp.single S (1 : R)) =
        (if k + m = 0 then (k : R) • (1 : Module.End R (FermionFock R)) else 0)
          (Finsupp.single S (1 : R)) := by
    simp only [← Finset.sum_smul]
    by_cases hkm0 : k + m = 0
    · have hm_eq : m = -k := eq_neg_of_add_eq_zero_right hkm0
      rw [ite_eq_left hkm0, LinearMap.smul_apply, one_apply_eq_self]; congr 1
      simp only [hm_eq, Finset.sum_sub_distrib]
      rw [Finset.sum_comm (s := I) (t := I)
        (f := fun i j ↦ if i = j + -k ∧ i + k = j ∧ 0 ≤ j then (1 : R) else 0)]
      have hsc (P : ℤ → Prop) [DecidablePred P] (c : ℤ) (hc : Prop) [Decidable hc]
          (hP : ∀ x, P x ↔ x = c ∧ hc) :
          (∑ x ∈ I, if P x then (1 : R) else 0) = if c ∈ I ∧ hc then (1 : R) else 0 := by
        simp_rw [hP]
        rw [Finset.sum_congr rfl fun x _ ↦
            show (if x = c ∧ hc then (1 : R) else 0) =
              if x = c then (if hc then (1 : R) else 0) else 0 by
              by_cases hx : x = c <;> by_cases hhc : hc <;> simp [hx, hhc],
          Finset.sum_ite_eq' I c]
        by_cases h1 : c ∈ I <;> by_cases h2 : hc <;> simp [h1, h2]
      rw [Finset.sum_congr rfl fun j _ ↦ hsc _ (j - k) (0 ≤ j) fun i ↦ by omega,
        Finset.sum_congr rfl fun i _ ↦ hsc _ (i + k) (0 ≤ i) fun j ↦ by omega]
      exact heisenberg_central_sum R k (by omega)
    · rw [ite_eq_right hkm0, LinearMap.zero_apply]
      have hzero (i j : ℤ) : (if i = j + m ∧ i + k = j ∧ 0 ≤ j then (1 : R) else 0) -
          (if i + k = j ∧ j + m = i ∧ 0 ≤ i then (1 : R) else 0) = 0 := by
        split_ifs <;> first | exact sub_self _ | (exfalso; omega)
      simp_rw [hzero, Finset.sum_const_zero, zero_smul]
  rw [hop_zero, zero_add, hcent]

/-! ### Non-vacuity and nontriviality witnesses -/

/-- Non-vacuity witness: there exists a Maya state of nonzero fermionic charge. -/
theorem exists_mayaState_charge_ne_zero : ∃ S : MayaState, S.charge ≠ 0 :=
  ⟨MayaState.vacuum.insertSite (-1), by simp⟩

/-- Over any nontrivial semiring `R`, the Dirac-sea vacuum `fermVacuum R` is nonzero. -/
theorem fermVacuum_ne_zero (R : Type*) [Semiring R] [Nontrivial R] : fermVacuum R ≠ 0 :=
  Finsupp.single_ne_zero.mpr one_ne_zero

/-- Over any nontrivial commutative ring `R`, `fermCreate R (-1)` acts nontrivially on
`fermVacuum R`, whereas `fermCreate R 0` annihilates `fermVacuum R`. -/
theorem fermCreate_vacuum_witness (R : Type*) [CommRing R] [Nontrivial R] :
    fermCreate R (-1) (fermVacuum R) ≠ 0 ∧ fermCreate R 0 (fermVacuum R) = 0 := by
  rw [fermVacuum_def]; refine ⟨fun hzero ↦ ?_, by simp⟩
  simp only [fermCreate_single, MayaState.vacuum_occ, show ¬ (0 : ℤ) ≤ -1 by omega,
    decide_false, ↓reduceIte, MayaState.vacuum_countLt] at hzero
  have h1 := congrArg (((-1 : R) ^ (-1 : ℤ).toNat) • ·) hzero
  rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul, smul_zero] at h1
  exact Finsupp.single_ne_zero.mpr one_ne_zero h1

/-- Over any nontrivial commutative ring `R`, the Heisenberg commutator
`⁅fermJ R 1, fermJ R (-1)⁆ (fermVacuum R)` is nonzero (and equals `fermVacuum R`). -/
theorem lie_fermJ_one_neg_one_vacuum_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    ⁅fermJ R 1, fermJ R (-1)⁆ (fermVacuum R) ≠ 0 := by
  rw [lie_fermJ, ite_eq_left (by omega), Int.cast_one, one_smul, one_apply_eq_self]
  exact fermVacuum_ne_zero R

end LaurentSeries
