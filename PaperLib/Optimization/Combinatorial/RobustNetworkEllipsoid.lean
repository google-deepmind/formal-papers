module

public import PaperLib.Optimization.Combinatorial.RobustNetworkEncoding
public import PaperLib.Optimization.LinearProgramming.RationalEllipsoidRun

import Mathlib.Data.Nat.Size
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lagrange-Dual Ellipsoid Reduction for Robust Network Design

This module defines the weighted-simplex parameterization, generalized separation oracle, and
binary-search routine `ellipsoidCongestionSearch` reducing linear-cost robust network design to
minimum-congestion robust network design via Lagrange duality and the finite-precision rational
ellipsoid method (`PaperLib.Optimization.LinearProgramming.RationalEllipsoidRun`).

Polynomial-time computability certificates and the dynamic / two-path specializations live in
`PaperLib.Optimization.Combinatorial.RobustNetworkReduction`.

## Main definitions

* `PaperLib.RobustNetwork.maxCapIdx`, `PaperLib.RobustNetwork.minCapVal`,
  `PaperLib.RobustNetwork.skipIdx`, `PaperLib.RobustNetwork.unskipIdx`,
  `PaperLib.RobustNetwork.liftSimplex`, `PaperLib.RobustNetwork.simplexSepOracle`:
  weighted-simplex parameterization and generalized separation oracle.
* `PaperLib.RobustNetwork.ellipsoidCongestionSearch`: generic Lagrange-dual rational ellipsoid
  and binary-search routine over a capacity list `caps`, accuracy `ε`, and linear-cost oracle.

## Main results

* `PaperLib.RobustNetwork.ellipsoidCongestionSearch_spec`: correctness of the generic
  Lagrange-dual ellipsoid reduction (`β* ≤ β̃ ≤ (1 + ε) α β*`).

## References

* M. Grötschel, L. Lovász, and A. Schrijver, *Geometric Algorithms and Combinatorial
  Optimization*, Springer, 1988, Section 3.2.
* W. Ben-Ameur and H. Kerivin, *Routing of uncertain traffic demands*, Optimization and
  Engineering 6(3) (2005), 283–313.
-/

public section

namespace PaperLib

namespace RobustNetwork

open Finset Matrix
open PaperLib.Optimization.RationalEllipsoid

/-! ### 1. Weighted-simplex parameterization (eliminating a maximum-capacity edge) -/

/-- Index of a maximum-capacity edge in `caps`. -/
@[expose] def maxCapIdx (caps : List ℚ) : ℕ :=
  (List.range caps.length).foldl
    (fun acc i => if caps.getD acc 0 < caps.getD i 0 then i else acc) 0

/-- Minimum capacity among `caps`. -/
@[expose] def minCapVal (caps : List ℚ) : ℚ :=
  (List.range caps.length).foldl
    (fun acc i => let q := caps.getD i 0; if q < acc then q else acc) (caps.getD 0 0)

/-- Bijection `Fin (m - 1) → {i : Fin m | i ≠ eMax}` skipping `eMax`. -/
def skipIdx (eMax j : ℕ) : ℕ :=
  if j < eMax then j else j + 1

theorem skipIdx_eq_ite (eMax j : ℕ) : skipIdx eMax j = if j < eMax then j else j + 1 := by rfl

/-- Inverse of `skipIdx eMax` on indices `i ≠ eMax`. -/
def unskipIdx (eMax i : ℕ) : ℕ :=
  if i < eMax then i else i - 1

theorem unskipIdx_eq_ite (eMax i : ℕ) : unskipIdx eMax i = if i < eMax then i else i - 1 := by rfl

/-- Lift reduced coordinates `y` (length `m - 1`) to the weighted simplex
`{λ ∈ ℝ^m | ∑ e, λ_e c_e = 1}` by setting `λ_{eMax} = (1 - ∑_{j} c_{skip j} y_j) / c_{eMax}`. -/
@[expose] def liftSimplex (caps : List ℚ) (eMax : ℕ) (y : List ℚ) : List ℚ :=
  let m := caps.length
  let cMax := caps.getD eMax 0
  let s := qSum ((List.range (m - 1)).map fun j => caps.getD (skipIdx eMax j) 0 * y.getD j 0)
  (List.range m).map fun i =>
    if i = eMax then (1 - s) / cMax else y.getD (unskipIdx eMax i) 0

/-- Generalized separation oracle for the dual level set `K(τ) ⊆ ℝ^{m - 1}` using a linear-cost
oracle `uAp`. -/
def simplexSepOracle (caps : List ℚ) (eMax : ℕ) (tau : ℚ) (uAp : List ℚ → List ℚ)
    (y : List ℚ) : Option (List ℚ) :=
  let m := caps.length
  let d := m - 1
  let negIdx : Option ℕ := (List.range d).find? fun j => decide (y.getD j 0 < 0)
  match negIdx with
  | some j => some ((List.range d).map fun k => if k = j then (-1 : ℚ) else 0)
  | none =>
      let s := qSum ((List.range d).map fun j => caps.getD (skipIdx eMax j) 0 * y.getD j 0)
      if 1 < s then
        some ((List.range d).map fun j => caps.getD (skipIdx eMax j) 0)
      else
        let lam := liftSimplex caps eMax y
        let u := uAp lam
        let val := qDot m lam u
        if val < tau then
          let cMax := caps.getD eMax 0
          let uMax := u.getD eMax 0
          some ((List.range d).map fun j =>
            (caps.getD (skipIdx eMax j) 0 / cMax) * uMax - u.getD (skipIdx eMax j) 0)
        else
          none

theorem simplexSepOracle_eq (caps : List ℚ) (eMax : ℕ) (tau : ℚ) (uAp : List ℚ → List ℚ)
    (y : List ℚ) :
    simplexSepOracle caps eMax tau uAp y =
      let m := caps.length
      let d := m - 1
      match (List.range d).find? fun j => decide (y.getD j 0 < 0) with
      | some j => some ((List.range d).map fun k => if k = j then (-1 : ℚ) else 0)
      | none =>
          let s := qSum ((List.range d).map fun j => caps.getD (skipIdx eMax j) 0 * y.getD j 0)
          if 1 < s then
            some ((List.range d).map fun j => caps.getD (skipIdx eMax j) 0)
          else
            let lam := liftSimplex caps eMax y
            let u := uAp lam
            let val := qDot m lam u
            if val < tau then
              let cMax := caps.getD eMax 0
              let uMax := u.getD eMax 0
              some ((List.range d).map fun j =>
                (caps.getD (skipIdx eMax j) 0 / cMax) * uMax - u.getD (skipIdx eMax j) 0)
            else
              none := by rfl

/-- Generic Lagrange-dual ellipsoid + binary-search routine returning a `(1 + ε) α`-approximation
to the minimum congestion `β*`. -/
@[expose] def ellipsoidCongestionSearch (caps : List ℚ) (eps : ℚ) (uAp : List ℚ → List ℚ) : ℚ :=
  let m := caps.length
  if m = 0 then
    0
  else if m = 1 then
    let c0 := caps.getD 0 1
    let lam0 : List ℚ := [1 / c0]
    let u0 := uAp lam0
    (1 / c0) * u0.getD 0 0
  else
    let cSum := qSum caps
    let cMin := minCapVal caps
    let eMax := maxCapIdx caps
    let lamUnif : List ℚ := List.replicate m (1 / cSum)
    let u0 := uAp lamUnif
    let v0 := qDot m lamUnif u0
    if v0 ≤ 0 then
      0
    else
      let delta := eps / 4
      let M := cSum / cMin
      let lo0 := v0
      let hi0 := M * v0
      let d := m - 1
      let r : ℚ := (delta * delta) / ((4 * (m : ℚ)) * cSum)
      let R : ℚ := 1 / cMin
      let par := mkParams d r R []
      let init := initState d R []
      let T : ℕ := (Int.toNat (Rat.floor (M / delta)) + 1).size
      let scale : ℕ := 2 ^ T
      let step : ℕ × ℕ → ℕ × ℕ := fun ab =>
        let mid := (ab.1 + ab.2) / 2
        let tau := lo0 + ((mid : ℚ) / (scale : ℚ)) * (hi0 - lo0)
        match run par (simplexSepOracle caps eMax tau uAp) init with
        | some _ => (mid, ab.2)
        | none => (ab.1, mid)
      let final := step^[T] (0, scale)
      let hi := lo0 + ((final.2 : ℚ) / (scale : ℚ)) * (hi0 - lo0)
      hi / (1 - delta)

/-! ### 2. Structural lemmas on `maxCapIdx`, `minCapVal`, `liftSimplex`, and `simplexSepOracle` -/

private theorem qSum_eq_sum (l : List ℚ) :
    (qSum l : ℝ) = ∑ i : Fin l.length, (l.getD i.val 0 : ℝ) := by
  have hfold : ∀ (xs : List ℚ) (acc : ℚ),
      ((xs.foldl (· + ·) acc : ℚ) : ℝ) =
        (acc : ℝ) + ∑ i : Fin xs.length, (xs.getD i.val 0 : ℝ) := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
        intro acc
        rw [List.foldl_cons, ih (acc + x)]
        simp only [List.length_cons, Fin.sum_univ_succ, List.getD_eq_getElem?_getD, Fin.val_zero,
          List.getElem?_cons_zero, Option.getD_some, Fin.val_succ, List.getElem?_cons_succ,
          Rat.cast_add]
        ring
  simpa [qSum] using hfold l 0

private theorem qSum_map_range (n : ℕ) (f : ℕ → ℚ) :
    (qSum ((List.range n).map f) : ℝ) = ∑ j : Fin n, (f j.val : ℝ) := by
  rw [qSum_eq_sum]
  refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun i => ?_
  simp only [finCongr_apply, Fin.val_cast, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by simpa using i.isLt), Option.map_some, Option.getD_some]

private theorem maxCapIdx_spec {caps : List ℚ} (hm : 0 < caps.length) :
    maxCapIdx caps < caps.length ∧
    ∀ i < caps.length, caps.getD i 0 ≤ caps.getD (maxCapIdx caps) 0 := by
  have hgen : ∀ n ≤ caps.length, 0 < n →
      let idx := (List.range n).foldl
        (fun acc i => if caps.getD acc 0 < caps.getD i 0 then i else acc) 0
      idx < n ∧ ∀ i < n, caps.getD i 0 ≤ caps.getD idx 0 := by
    intro n hn hpos
    induction n with
    | zero => omega
    | succ n ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        by_cases hn0 : n = 0
        · subst hn0; simp
        · obtain ⟨hidx, hle⟩ := ih (by omega) (by omega)
          set prev := (List.range n).foldl _ 0
          split_ifs with hlt
          · refine ⟨by omega, fun i hi => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
            · exact (hle i hi').trans hlt.le
            · exact le_rfl
          · refine ⟨by omega, fun i hi => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
            · exact hle i hi'
            · exact not_lt.mp hlt
  exact hgen caps.length le_rfl hm

private theorem minCapVal_spec {caps : List ℚ} (hm : 0 < caps.length) :
    minCapVal caps ∈ caps ∧ ∀ i < caps.length, minCapVal caps ≤ caps.getD i 0 := by
  have hgen : ∀ n ≤ caps.length, 0 < n →
      let v := (List.range n).foldl
        (fun acc i => let q := caps.getD i 0; if q < acc then q else acc) (caps.getD 0 0)
      v ∈ caps ∧ ∀ i < n, v ≤ caps.getD i 0 := by
    intro n hn hpos
    induction n with
    | zero => omega
    | succ n ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        by_cases hn0 : n = 0
        · subst hn0
          simp only [List.range_zero, List.foldl_nil, lt_self_iff_false, ↓reduceIte]
          refine ⟨by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
            exact List.getElem_mem hm, fun i hi => by
              have : i = 0 := by omega
              subst this; exact le_rfl⟩
        · obtain ⟨hmem, hle⟩ := ih (by omega) (by omega)
          dsimp only
          split_ifs with hlt
          · refine ⟨by
              have hlt' : n < caps.length := by omega
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some]
              exact List.getElem_mem hlt', fun i hi => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
            · exact hlt.le.trans (hle i hi')
            · exact le_rfl
          · refine ⟨hmem, fun i hi => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
            · exact hle i hi'
            · exact not_lt.mp hlt
  exact hgen caps.length le_rfl hm

private theorem skipIdx_lt {m eMax j : ℕ} (he : eMax < m) (hj : j < m - 1) :
    skipIdx eMax j < m := by
  unfold skipIdx; split_ifs <;> omega

@[simp]
theorem skipIdx_ne {eMax j : ℕ} : skipIdx eMax j ≠ eMax := by
  unfold skipIdx; split_ifs <;> omega

@[simp]
theorem unskipIdx_skipIdx {eMax j : ℕ} : unskipIdx eMax (skipIdx eMax j) = j := by
  unfold unskipIdx skipIdx; split_ifs <;> omega

private theorem skipIdx_unskipIdx {eMax i : ℕ} (hne : i ≠ eMax) :
    skipIdx eMax (unskipIdx eMax i) = i := by
  unfold skipIdx unskipIdx; split_ifs <;> omega

private theorem unskipIdx_lt {m eMax i : ℕ} (he : eMax < m) (hi : i < m) (hne : i ≠ eMax) :
    unskipIdx eMax i < m - 1 := by
  unfold unskipIdx; split_ifs <;> omega

private theorem sum_fin_split {m eMax : ℕ} (he : eMax < m) (f : Fin m → ℝ) :
    ∑ i : Fin m, f i = f ⟨eMax, he⟩ +
      ∑ j : Fin (m - 1), f ⟨skipIdx eMax j.val, skipIdx_lt he j.isLt⟩ := by
  have heq : (Finset.univ : Finset (Fin m)) =
      insert ⟨eMax, he⟩ (Finset.univ.erase ⟨eMax, he⟩) :=
    (Finset.insert_erase (Finset.mem_univ _)).symm
  rw [heq, Finset.sum_insert (Finset.notMem_erase _ _)]
  congr 1
  symm
  refine Finset.sum_bij (fun j _ => ⟨skipIdx eMax j.val, skipIdx_lt he j.isLt⟩) ?_ ?_ ?_ ?_
  · intro j _
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff]
    exact skipIdx_ne
  · intro j₁ _ j₂ _ h
    have hval : skipIdx eMax j₁.val = skipIdx eMax j₂.val := congrArg Fin.val h
    have := congrArg (unskipIdx eMax) hval
    rw [unskipIdx_skipIdx, unskipIdx_skipIdx] at this
    exact Fin.ext this
  · intro i hi
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff] at hi
    exact ⟨⟨unskipIdx eMax i.val, unskipIdx_lt he i.isLt hi⟩, Finset.mem_univ _,
      Fin.ext (skipIdx_unskipIdx hi)⟩
  · intro _ _; rfl

private theorem liftSimplex_dot_cap {caps : List ℚ} {eMax : ℕ} (he : eMax < caps.length)
    (hcMax : (caps.getD eMax 0 : ℝ) ≠ 0) (y : List ℚ) :
    ∑ i : Fin caps.length,
      (toVec caps.length (liftSimplex caps eMax y) i) * (caps.getD i.val 0 : ℝ) = 1 := by
  rw [sum_fin_split he]
  have hmax : toVec caps.length (liftSimplex caps eMax y) ⟨eMax, he⟩ =
      ((1 : ℝ) - ∑ j : Fin (caps.length - 1),
        (caps.getD (skipIdx eMax j.val) 0 : ℝ) * (toVec (caps.length - 1) y j)) /
        (caps.getD eMax 0 : ℝ) := by
    simp only [toVec_apply, liftSimplex, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range he, Option.map_some, Option.getD_some, ↓reduceIte, Rat.cast_div,
      Rat.cast_sub, Rat.cast_one, qSum_map_range, Rat.cast_mul]
  rw [hmax, div_mul_cancel₀ _ hcMax]
  have hrest :
      (∑ j : Fin (caps.length - 1),
        toVec caps.length (liftSimplex caps eMax y) ⟨skipIdx eMax j.val, skipIdx_lt he j.isLt⟩ *
          (caps.getD (skipIdx eMax j.val) 0 : ℝ)) =
      ∑ j : Fin (caps.length - 1),
        (caps.getD (skipIdx eMax j.val) 0 : ℝ) * toVec (caps.length - 1) y j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hne : skipIdx eMax j.val ≠ eMax := skipIdx_ne
    simp only [toVec_apply, liftSimplex, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (skipIdx_lt he j.isLt), Option.map_some, Option.getD_some, hne,
      ↓reduceIte, unskipIdx_skipIdx, mul_comm]
  rw [hrest]
  ring

private theorem liftSimplex_dot_vec {caps : List ℚ} {eMax : ℕ} (he : eMax < caps.length)
    (y u : List ℚ) :
    ∑ i : Fin caps.length,
      (toVec caps.length (liftSimplex caps eMax y) i) * (toVec caps.length u i) =
    (toVec caps.length u ⟨eMax, he⟩) / (caps.getD eMax 0 : ℝ) -
      ∑ j : Fin (caps.length - 1),
        ((caps.getD (skipIdx eMax j.val) 0 : ℝ) / (caps.getD eMax 0 : ℝ) *
          toVec caps.length u ⟨eMax, he⟩ -
          toVec caps.length u ⟨skipIdx eMax j.val, skipIdx_lt he j.isLt⟩) *
        toVec (caps.length - 1) y j := by
  rw [sum_fin_split he]
  have hmax : toVec caps.length (liftSimplex caps eMax y) ⟨eMax, he⟩ =
      ((1 : ℝ) - ∑ j : Fin (caps.length - 1),
        (caps.getD (skipIdx eMax j.val) 0 : ℝ) * (toVec (caps.length - 1) y j)) /
        (caps.getD eMax 0 : ℝ) := by
    simp only [toVec_apply, liftSimplex, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range he, Option.map_some, Option.getD_some, ↓reduceIte, Rat.cast_div,
      Rat.cast_sub, Rat.cast_one, qSum_map_range, Rat.cast_mul]
  have hrest :
      (∑ j : Fin (caps.length - 1),
        toVec caps.length (liftSimplex caps eMax y) ⟨skipIdx eMax j.val, skipIdx_lt he j.isLt⟩ *
          toVec caps.length u ⟨skipIdx eMax j.val, skipIdx_lt he j.isLt⟩) =
      ∑ j : Fin (caps.length - 1),
        toVec (caps.length - 1) y j *
          toVec caps.length u ⟨skipIdx eMax j.val, skipIdx_lt he j.isLt⟩ := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hne : skipIdx eMax j.val ≠ eMax := skipIdx_ne
    simp [toVec_apply, liftSimplex, List.getD_eq_getElem?_getD, skipIdx_lt he j.isLt, hne,
      unskipIdx_skipIdx]
  rw [hmax, hrest, sub_div, sub_mul, Finset.sum_div, Finset.sum_mul, one_div_mul_eq_div]
  have hcomb :
      (∑ j : Fin (caps.length - 1),
        (caps.getD (skipIdx eMax j.val) 0 : ℝ) * toVec (caps.length - 1) y j /
          (caps.getD eMax 0 : ℝ) * toVec caps.length u ⟨eMax, he⟩) -
      (∑ j : Fin (caps.length - 1),
        toVec (caps.length - 1) y j *
          toVec caps.length u ⟨skipIdx eMax j.val, skipIdx_lt he j.isLt⟩) =
      ∑ j : Fin (caps.length - 1),
        ((caps.getD (skipIdx eMax j.val) 0 : ℝ) / (caps.getD eMax 0 : ℝ) *
          toVec caps.length u ⟨eMax, he⟩ -
          toVec caps.length u ⟨skipIdx eMax j.val, skipIdx_lt he j.isLt⟩) *
        toVec (caps.length - 1) y j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  linarith [hcomb]

/-- Reduced dual level set `K(τ)` in `ℝ^{m - 1}` for threshold `τ`. -/
private def dualLevelSet (caps : List ℚ) {eMax : ℕ} (he : eMax < caps.length)
    (U : Set (Fin caps.length → ℝ)) (τ : ℝ) : Set (Fin (caps.length - 1) → ℝ) :=
  {x | (∀ j, 0 ≤ x j) ∧
    (∑ j : Fin (caps.length - 1), (caps.getD (skipIdx eMax j.val) 0 : ℝ) * x j ≤ 1) ∧
    τ ≤ minLinearCost (fun i =>
      if h : i.val = eMax then
        (1 - ∑ j : Fin (caps.length - 1), (caps.getD (skipIdx eMax j.val) 0 : ℝ) * x j) /
          (caps.getD eMax 0 : ℝ)
      else x ⟨unskipIdx eMax i.val, unskipIdx_lt he i.isLt h⟩) U}

private theorem liftSimplex_toVec_eq {caps : List ℚ} {eMax : ℕ} (he : eMax < caps.length)
    (y : List ℚ) (i : Fin caps.length) :
    toVec caps.length (liftSimplex caps eMax y) i =
    if h : i.val = eMax then
      (1 - ∑ j : Fin (caps.length - 1),
        (caps.getD (skipIdx eMax j.val) 0 : ℝ) * toVec (caps.length - 1) y j) /
        (caps.getD eMax 0 : ℝ)
    else toVec (caps.length - 1) y ⟨unskipIdx eMax i.val, unskipIdx_lt he i.isLt h⟩ := by
  by_cases h : i.val = eMax
  · have hi_eq : i = ⟨eMax, he⟩ := Fin.ext h
    subst hi_eq
    simp only [dite_true, toVec_apply, liftSimplex, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range he, Option.map_some, Option.getD_some, ↓reduceIte,
      Rat.cast_div, Rat.cast_sub, Rat.cast_one, qSum_map_range, Rat.cast_mul]
  · simp [h, toVec_apply, liftSimplex, List.getD_eq_getElem?_getD, i.isLt]

private theorem isGeneralizedSepOracle_simplexSepOracle {caps : List ℚ} {eMax : ℕ}
    (hm2 : 2 ≤ caps.length) (he : eMax < caps.length) (hc_pos : ∀ q ∈ caps, 0 < q)
    {U : Set (Fin caps.length → ℝ)} (hU_nn : ∀ u ∈ U, ∀ e, 0 ≤ u e)
    {uAp : List ℚ → List ℚ} {tau : ℚ}
    (huAp_mem : ∀ costs : List ℚ, costs.length = caps.length → (∀ q ∈ costs, 0 ≤ q) →
      (fun i : Fin caps.length => ((uAp costs).getD i.val 0 : ℝ)) ∈ U) :
    IsGeneralizedSepOracle (caps.length - 1) (dualLevelSet caps he U (tau : ℝ))
      (simplexSepOracle caps eMax tau uAp) := by
  have hd_pos : 0 < caps.length - 1 := by omega
  have hc_pos_idx : ∀ i < caps.length, (0 : ℚ) < caps.getD i 0 := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hc_pos _ (List.getElem_mem hi)
  have hcMax_pos : (0 : ℝ) < (caps.getD eMax 0 : ℝ) := by exact_mod_cast hc_pos_idx eMax he
  rw [isGeneralizedSepOracle_iff]
  intro z a hsep
  unfold simplexSepOracle at hsep
  dsimp only at hsep
  cases hneg : (List.range (caps.length - 1)).find? (fun j => decide (z.getD j 0 < 0)) with
  | some j =>
      simp only [hneg, Option.some.injEq] at hsep
      subst hsep
      have hmem := List.find?_some hneg
      simp only [decide_eq_true_eq] at hmem
      have hj_lt : j < caps.length - 1 := by
        have := List.mem_of_find?_eq_some hneg; simpa using this
      have hne0 :
          toVec (caps.length - 1) ((List.range (caps.length - 1)).map
            fun k => if k = j then (-1 : ℚ) else 0) ≠ 0 := by
        intro hz
        have := congrFun hz ⟨j, hj_lt⟩
        simp [toVec_apply, List.getD_eq_getElem?_getD, hj_lt] at this
      refine ⟨fun hz => (hne0 hz).elim, fun _ x hx => ?_⟩
      have hx_dot :
          toVec (caps.length - 1) ((List.range (caps.length - 1)).map
            fun k => if k = j then (-1 : ℚ) else 0) ⬝ᵥ x = -x ⟨j, hj_lt⟩ := by
        rw [dotProduct, Fintype.sum_eq_single ⟨j, hj_lt⟩]
        · simp [toVec_apply, List.getD_eq_getElem?_getD, hj_lt]
        · intro k hk
          have hne : k.val ≠ j := fun h => hk (Fin.ext h)
          simp [toVec_apply, List.getD_eq_getElem?_getD, k.isLt, hne]
      have hz_dot :
          toVec (caps.length - 1) ((List.range (caps.length - 1)).map
            fun k => if k = j then (-1 : ℚ) else 0) ⬝ᵥ toVec (caps.length - 1) z =
            -(z.getD j 0 : ℝ) := by
        rw [dotProduct, Fintype.sum_eq_single ⟨j, hj_lt⟩]
        · simp [toVec_apply, List.getD_eq_getElem?_getD, hj_lt]
        · intro k hk
          have hne : k.val ≠ j := fun h => hk (Fin.ext h)
          simp [toVec_apply, List.getD_eq_getElem?_getD, k.isLt, hne]
      rw [hx_dot, hz_dot]
      have hzj : (z.getD j 0 : ℝ) < 0 := by exact_mod_cast hmem
      linarith [hx.1 ⟨j, hj_lt⟩]
  | none =>
      simp only [hneg] at hsep
      have hznn : ∀ j < caps.length - 1, 0 ≤ z.getD j 0 := by
        intro j hj
        have hnf := List.find?_eq_none.mp hneg j (List.mem_range.mpr hj)
        simp only [decide_eq_true_eq, not_lt] at hnf
        exact hnf
      split_ifs at hsep with hs1 hval
      · simp only [Option.some.injEq] at hsep
        subst hsep
        have hne0 : toVec (caps.length - 1)
            ((List.range (caps.length - 1)).map fun j => caps.getD (skipIdx eMax j) 0) ≠ 0 := by
          intro hz
          have := congrFun hz ⟨0, hd_pos⟩
          simp only [toVec_apply, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range hd_pos, Option.map_some, Option.getD_some, Pi.zero_apply] at this
          have hpos : (0 : ℝ) < (caps.getD (skipIdx eMax 0) 0 : ℝ) := by
            exact_mod_cast hc_pos_idx _ (skipIdx_lt he hd_pos)
          rw [List.getD_eq_getElem?_getD] at hpos
          linarith
        refine ⟨fun hz => (hne0 hz).elim, fun _ x hx => ?_⟩
        have hx_dot :
            toVec (caps.length - 1)
              ((List.range (caps.length - 1)).map fun j => caps.getD (skipIdx eMax j) 0) ⬝ᵥ x =
              ∑ j : Fin (caps.length - 1), (caps.getD (skipIdx eMax j.val) 0 : ℝ) * x j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [toVec_apply, List.getD_eq_getElem?_getD, j.isLt]
        have hz_dot :
            toVec (caps.length - 1)
              ((List.range (caps.length - 1)).map fun j => caps.getD (skipIdx eMax j) 0) ⬝ᵥ
                toVec (caps.length - 1) z =
              (qSum ((List.range (caps.length - 1)).map fun j =>
                caps.getD (skipIdx eMax j) 0 * z.getD j 0) : ℝ) := by
          rw [qSum_map_range]
          simp only [dotProduct]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [toVec_apply, List.getD_eq_getElem?_getD, j.isLt]
        rw [hx_dot, hz_dot]
        exact hx.2.1.trans_lt (by exact_mod_cast hs1)
      · simp only [Option.some.injEq] at hsep
        subst hsep
        set lam := liftSimplex caps eMax z
        set u := uAp lam
        set cutVec : List ℚ := (List.range (caps.length - 1)).map fun j =>
          (caps.getD (skipIdx eMax j) 0 / caps.getD eMax 0) * u.getD eMax 0 -
            u.getD (skipIdx eMax j) 0
        have hlam_len : lam.length = caps.length := by simp [lam, liftSimplex]
        have hlam_nn : ∀ q ∈ lam, 0 ≤ q := by
          intro q hq
          simp only [lam, liftSimplex, List.mem_map, List.mem_range] at hq
          obtain ⟨i, hi, rfl⟩ := hq
          split_ifs with hie
          · refine div_nonneg (sub_nonneg.mpr (not_lt.mp hs1)) (hc_pos_idx eMax he).le
          · exact hznn _ (unskipIdx_lt he hi hie)
        have hu_mem : (fun i : Fin caps.length => (u.getD i.val 0 : ℝ)) ∈ U :=
          huAp_mem lam hlam_len hlam_nn
        have hdot_lt :
            ∑ i : Fin caps.length, (toVec caps.length lam i) * (toVec caps.length u i) <
              (tau : ℝ) := by
          have hqdot_eq : (qDot caps.length lam u : ℝ) =
              ∑ i : Fin caps.length, (toVec caps.length lam i) * (toVec caps.length u i) := by
            rw [toVec_qDot]; rfl
          rw [← hqdot_eq]
          exact_mod_cast hval
        have hkey : ∀ x ∈ dualLevelSet caps he U (tau : ℝ),
            toVec (caps.length - 1) cutVec ⬝ᵥ x -
              toVec (caps.length - 1) cutVec ⬝ᵥ toVec (caps.length - 1) z < 0 := by
          intro x hx
          have hdot_x : (tau : ℝ) ≤
              ∑ i : Fin caps.length, (if h : i.val = eMax then
                (1 - ∑ j : Fin (caps.length - 1),
                  (caps.getD (skipIdx eMax j.val) 0 : ℝ) * x j) / (caps.getD eMax 0 : ℝ)
              else x ⟨unskipIdx eMax i.val, unskipIdx_lt he i.isLt h⟩) *
                (toVec caps.length u i) := by
            have hu_mem' : toVec caps.length u ∈ U := by
              convert hu_mem using 1
              ext i
              exact toVec_apply caps.length u i
            have hle_inf :
                minLinearCost (fun i : Fin caps.length =>
                  if h : i.val = eMax then
                    (1 - ∑ j : Fin (caps.length - 1),
                      (caps.getD (skipIdx eMax j.val) 0 : ℝ) * x j) / (caps.getD eMax 0 : ℝ)
                  else x ⟨unskipIdx eMax i.val, unskipIdx_lt he i.isLt h⟩) U ≤
                ∑ i : Fin caps.length,
                  (if h : i.val = eMax then
                    (1 - ∑ j : Fin (caps.length - 1),
                      (caps.getD (skipIdx eMax j.val) 0 : ℝ) * x j) / (caps.getD eMax 0 : ℝ)
                  else x ⟨unskipIdx eMax i.val, unskipIdx_lt he i.isLt h⟩) *
                    (toVec caps.length u i) := by
              refine minLinearCost_le (fun i => ?_) hU_nn hu_mem'
              by_cases hi : i.val = eMax
              · simp only [hi, dite_true]
                exact div_nonneg (sub_nonneg.mpr hx.2.1) hcMax_pos.le
              · simp only [hi, dite_false]; exact hx.1 _
            exact hx.2.2.trans hle_inf
          have ha_dot (w : Fin (caps.length - 1) → ℝ) :
              toVec (caps.length - 1) cutVec ⬝ᵥ w =
              ∑ j : Fin (caps.length - 1),
                ((caps.getD (skipIdx eMax j.val) 0 : ℝ) / (caps.getD eMax 0 : ℝ) *
                  toVec caps.length u ⟨eMax, he⟩ -
                  toVec caps.length u ⟨skipIdx eMax j.val, skipIdx_lt he j.isLt⟩) * w j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [cutVec, toVec_apply, List.getD_eq_getElem?_getD, j.isLt]
          have hsplit_x :
              ∑ i : Fin caps.length, (if h : i.val = eMax then
                (1 - ∑ j : Fin (caps.length - 1),
                  (caps.getD (skipIdx eMax j.val) 0 : ℝ) * x j) / (caps.getD eMax 0 : ℝ)
              else x ⟨unskipIdx eMax i.val, unskipIdx_lt he i.isLt h⟩) * (toVec caps.length u i) =
              toVec caps.length u ⟨eMax, he⟩ / (caps.getD eMax 0 : ℝ) -
                ∑ j : Fin (caps.length - 1),
                  ((caps.getD (skipIdx eMax j.val) 0 : ℝ) / (caps.getD eMax 0 : ℝ) *
                    toVec caps.length u ⟨eMax, he⟩ -
                    toVec caps.length u ⟨skipIdx eMax j.val, skipIdx_lt he j.isLt⟩) * x j := by
            rw [sum_fin_split he]
            simp only [dite_true]
            have hrest :
                (∑ j : Fin (caps.length - 1),
                  (if h : skipIdx eMax j.val = eMax then
                    (1 - ∑ k : Fin (caps.length - 1),
                      (caps.getD (skipIdx eMax k.val) 0 : ℝ) * x k) / (caps.getD eMax 0 : ℝ)
                  else x ⟨unskipIdx eMax (skipIdx eMax j.val),
                    unskipIdx_lt he (skipIdx_lt he j.isLt) h⟩) *
                    toVec caps.length u ⟨skipIdx eMax j.val, skipIdx_lt he j.isLt⟩) =
                ∑ j : Fin (caps.length - 1),
                  x j * toVec caps.length u ⟨skipIdx eMax j.val, skipIdx_lt he j.isLt⟩ := by
              refine Finset.sum_congr rfl fun j _ => ?_
              have hne : skipIdx eMax j.val ≠ eMax := skipIdx_ne
              simp [hne, unskipIdx_skipIdx]
            rw [hrest, sub_div, sub_mul, Finset.sum_div, Finset.sum_mul, one_div_mul_eq_div]
            have hcomb :
                (∑ j : Fin (caps.length - 1),
                  (caps.getD (skipIdx eMax j.val) 0 : ℝ) * x j / (caps.getD eMax 0 : ℝ) *
                    toVec caps.length u ⟨eMax, he⟩) -
                (∑ j : Fin (caps.length - 1),
                  x j * toVec caps.length u ⟨skipIdx eMax j.val, skipIdx_lt he j.isLt⟩) =
                ∑ j : Fin (caps.length - 1),
                  ((caps.getD (skipIdx eMax j.val) 0 : ℝ) / (caps.getD eMax 0 : ℝ) *
                    toVec caps.length u ⟨eMax, he⟩ -
                    toVec caps.length u ⟨skipIdx eMax j.val, skipIdx_lt he j.isLt⟩) * x j := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
            linarith [hcomb]
          have hz_eq := liftSimplex_dot_vec he z u
          rw [ha_dot x, ha_dot (toVec (caps.length - 1) z)]
          linarith
        exact ⟨fun hz => Set.eq_empty_iff_forall_notMem.mpr fun x hx => by
            have := hkey x hx; rw [hz, zero_dotProduct, zero_dotProduct] at this; linarith,
          fun _ x hx => by linarith [hkey x hx]⟩

/-! ### 3. Main correctness theorem for `ellipsoidCongestionSearch` -/

/-- **Generic Lagrange-dual ellipsoid correctness theorem**: given a polynomial-time
`α`-approximation linear-cost oracle returning feasible vectors in `U` (a nonempty matrix
polyhedron contained in `ℝ₊^m`), and any rational `0 < ε ≤ 1`, `ellipsoidCongestionSearch`
computes a `(1 + ε) α`-approximation to `minCongestion c U`. -/
theorem ellipsoidCongestionSearch_spec {caps : List ℚ} (hm : 0 < caps.length)
    (hc_pos : ∀ q ∈ caps, 0 < q) {eps : ℚ} (heps_pos : 0 < eps) (heps_le : eps ≤ 1)
    {U : Set (Fin caps.length → ℝ)} (hU_poly : IsMatrixPolyhedron U) (hU_ne : U.Nonempty)
    (hU_nn : ∀ u ∈ U, ∀ e, 0 ≤ u e)
    {α : ℝ} (hα : 1 ≤ α) {uAp : List ℚ → List ℚ}
    (huAp : ∀ costs : List ℚ, costs.length = caps.length → (∀ q ∈ costs, 0 ≤ q) →
      (uAp costs).length = caps.length ∧
      (fun e : Fin caps.length => ((uAp costs).getD e.val 0 : ℝ)) ∈ U ∧
      ∑ e : Fin caps.length, (costs.getD e.val 0 : ℝ) * ((uAp costs).getD e.val 0 : ℝ) ≤
        α * minLinearCost (fun e => (costs.getD e.val 0 : ℝ)) U) :
    let c : Fin caps.length → ℝ := fun e => (caps.getD e.val 0 : ℝ)
    minCongestion c U ≤ (ellipsoidCongestionSearch caps eps uAp : ℝ) ∧
    (ellipsoidCongestionSearch caps eps uAp : ℝ) ≤ (1 + (eps : ℝ)) * α * minCongestion c U := by
  intro c
  have hc_pos_r : ∀ e : Fin caps.length, 0 < c e := fun e => by
    have hmem : caps.getD e.val 0 ∈ caps := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem e.isLt, Option.getD_some]
      exact List.getElem_mem e.isLt
    dsimp only [c]
    exact_mod_cast hc_pos _ hmem
  have hβ_nn : 0 ≤ minCongestion c U := minCongestion_nonneg c U
  by_cases hm1 : caps.length = 1
  · -- Single-edge case: unique dual vector `1 / c 0`.
    simp only [ellipsoidCongestionSearch, hm1, Nat.one_ne_zero, ↓reduceIte]
    set c0 : ℚ := caps.getD 0 1
    have h0lt : 0 < caps.length := by omega
    have hc0_eq : c0 = caps.getD 0 0 := by
      dsimp only [c0]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0lt,
        Option.getD_some, Option.getD_some]
    have hc0_pos : (0 : ℚ) < c0 := by
      rw [hc0_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0lt, Option.getD_some]
      exact hc_pos _ (List.getElem_mem h0lt)
    have hc0_r : (0 : ℝ) < (c0 : ℝ) := by exact_mod_cast hc0_pos
    have hlam_len : ([1 / c0] : List ℚ).length = caps.length := by simp [hm1]
    have hlam_nn : ∀ q ∈ ([1 / c0] : List ℚ), 0 ≤ q := by
      intro q hq; rw [List.mem_singleton] at hq; subst hq; positivity
    obtain ⟨_, hu_mem, hu_le⟩ := huAp [1 / c0] hlam_len hlam_nn
    let _ : Nonempty (Fin caps.length) := ⟨⟨0, hm⟩⟩
    obtain ⟨lamStar, hlamStar, hdual_eq⟩ :=
      exists_dual_eq_minCongestion hc_pos_r hU_ne hU_nn hU_poly
    have hlam_eq : lamStar = fun e => (([1 / c0] : List ℚ).getD e.val 0 : ℝ) := by
      ext e
      have he0 : e.val = 0 := by omega
      have hsum := (mem_congestionSimplex_iff.mp hlamStar).2
      rw [Fintype.sum_eq_single e (fun e' he' => (he' (Fin.ext (by omega))).elim)] at hsum
      have hce : c e = (c0 : ℝ) := by dsimp only [c]; rw [hc0_eq, he0]
      rw [hce] at hsum
      have : lamStar e = 1 / (c0 : ℝ) := by
        rw [eq_div_iff hc0_r.ne']; linarith
      simp [this, he0]
    rw [hlam_eq] at hdual_eq
    have hval_eq :
        (∑ e : Fin caps.length,
          (([1 / c0] : List ℚ).getD e.val 0 : ℝ) * ((uAp [1 / c0]).getD e.val 0 : ℝ)) =
        (((1 / c0) * (uAp [1 / c0]).getD 0 0 : ℚ) : ℝ) := by
      rw [Fintype.sum_eq_single ⟨0, by omega⟩ (fun e' he' => (he' (Fin.ext (by omega))).elim)]
      simp
    rw [← hval_eq]
    have hlb : minCongestion c U ≤
        ∑ e : Fin caps.length,
          (([1 / c0] : List ℚ).getD e.val 0 : ℝ) * ((uAp [1 / c0]).getD e.val 0 : ℝ) := by
      rw [← hdual_eq]
      exact minLinearCost_le (fun e => by
        have hlt1 : e.val < ([1 / c0] : List ℚ).length := by simp; omega
        have hmem1 : ([1 / c0] : List ℚ).getD e.val 0 ∈ ([1 / c0] : List ℚ) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1, Option.getD_some]
          exact List.getElem_mem hlt1
        exact_mod_cast hlam_nn _ hmem1) hU_nn hu_mem
    have hub : ∑ e : Fin caps.length,
          (([1 / c0] : List ℚ).getD e.val 0 : ℝ) * ((uAp [1 / c0]).getD e.val 0 : ℝ) ≤
        (1 + (eps : ℝ)) * α * minCongestion c U := by
      rw [hdual_eq] at hu_le
      have h1 : α * minCongestion c U ≤ (1 + (eps : ℝ)) * α * minCongestion c U := by
        have : (0 : ℝ) ≤ (eps : ℝ) := by exact_mod_cast heps_pos.le
        nlinarith
      exact hu_le.trans h1
    exact ⟨hlb, hub⟩
  · -- General case `m ≥ 2`.
    have hm2 : 2 ≤ caps.length := by omega
    have hm0 : caps.length ≠ 0 := by omega
    simp only [ellipsoidCongestionSearch, hm0, ↓reduceIte, hm1]
    set cSum : ℚ := qSum caps
    set cMin : ℚ := minCapVal caps
    set eMax : ℕ := maxCapIdx caps
    obtain ⟨heMax, hleMax⟩ := maxCapIdx_spec hm
    obtain ⟨hcMin_mem, hcMin_le⟩ := minCapVal_spec hm
    have hcMin_pos : (0 : ℚ) < cMin := hc_pos _ hcMin_mem
    have hcMin_r : (0 : ℝ) < (cMin : ℝ) := by exact_mod_cast hcMin_pos
    have hcSum_eq : (cSum : ℝ) = ∑ e : Fin caps.length, c e := qSum_eq_sum caps
    have hcMin_le_c : ∀ e : Fin caps.length, (cMin : ℝ) ≤ c e := fun e => by
      dsimp only [c]
      exact_mod_cast hcMin_le e.val e.isLt
    have hc_le_cSum : ∀ e : Fin caps.length, c e ≤ (cSum : ℝ) := fun e => by
      rw [hcSum_eq]
      exact Finset.single_le_sum (fun i _ => (hc_pos_r i).le) (Finset.mem_univ e)
    have hcSum_pos_r : (0 : ℝ) < (cSum : ℝ) :=
      lt_of_lt_of_le (hc_pos_r ⟨0, hm⟩) (hc_le_cSum ⟨0, hm⟩)
    have hcSum_pos : (0 : ℚ) < cSum := by exact_mod_cast hcSum_pos_r
    have hcMin_le_cSum : cMin ≤ cSum := by
      exact_mod_cast (hcMin_le_c ⟨0, hm⟩).trans (hc_le_cSum ⟨0, hm⟩)
    set lamUnif : List ℚ := List.replicate caps.length (1 / cSum)
    set u0 := uAp lamUnif
    set v0 := qDot caps.length lamUnif u0
    have hlamUnif_len : lamUnif.length = caps.length := List.length_replicate
    have hlamUnif_nn : ∀ q ∈ lamUnif, 0 ≤ q := by
      intro q hq; rw [List.mem_replicate] at hq; rw [hq.2]; positivity
    obtain ⟨hu0_len, hu0_mem, hu0_le⟩ := huAp lamUnif hlamUnif_len hlamUnif_nn
    have hlamUnif_simplex :
        (fun e : Fin caps.length => (lamUnif.getD e.val 0 : ℝ)) ∈ congestionSimplex c := by
      rw [mem_congestionSimplex_iff]
      refine ⟨fun e => by
        simp only [lamUnif, List.getD_eq_getElem?_getD, List.getElem?_replicate, e.isLt, ↓reduceIte,
          Option.getD_some]
        positivity, ?_⟩
      simp only [lamUnif, List.getD_eq_getElem?_getD, List.getElem?_replicate,
        show ∀ e : Fin caps.length, e.val < caps.length from fun e => e.isLt, ↓reduceIte,
        Option.getD_some, Rat.cast_div, Rat.cast_one]
      rw [← Finset.mul_sum, ← hcSum_eq, one_div_mul_cancel hcSum_pos_r.ne']
    have hv0_eq : (v0 : ℝ) =
        ∑ e : Fin caps.length, (lamUnif.getD e.val 0 : ℝ) * ((u0.getD e.val 0 : ℝ)) := by
      rw [toVec_qDot]; simp only [dotProduct, toVec_apply]
    have hv0_nn : (0 : ℝ) ≤ (v0 : ℝ) := by
      rw [hv0_eq]
      exact Finset.sum_nonneg fun e _ =>
        mul_nonneg ((mem_congestionSimplex_iff.mp hlamUnif_simplex).1 e) (hU_nn _ hu0_mem e)
    have hv0_le : (v0 : ℝ) ≤ α * minCongestion c U := by
      rw [hv0_eq]
      exact hu0_le.trans (mul_le_mul_of_nonneg_left
        (minLinearCost_le_minCongestion hc_pos_r hlamUnif_simplex hU_ne hU_nn) (by linarith))
    -- Handle `v0 ≤ 0` (`u0 = 0 ∈ U ⇒ β* = 0`).
    by_cases hv0_zero : v0 ≤ 0
    · simp only [hv0_zero, ↓reduceIte, Rat.cast_zero]
      have hv0_r0 : (v0 : ℝ) = 0 := le_antisymm (by exact_mod_cast hv0_zero) hv0_nn
      have hu0_zero : ∀ e : Fin caps.length, (u0.getD e.val 0 : ℝ) = 0 := by
        intro e
        have hterm_le : (lamUnif.getD e.val 0 : ℝ) * (u0.getD e.val 0 : ℝ) ≤ 0 := by
          have := Finset.single_le_sum (fun i _ =>
            mul_nonneg ((mem_congestionSimplex_iff.mp hlamUnif_simplex).1 i) (hU_nn _ hu0_mem i))
            (Finset.mem_univ e)
          linarith [hv0_eq, hv0_r0]
        have hlam_pos : (0 : ℝ) < (lamUnif.getD e.val 0 : ℝ) := by
          simp only [lamUnif, List.getD_eq_getElem?_getD, List.getElem?_replicate, e.isLt,
            ↓reduceIte, Option.getD_some]
          positivity
        have hnn := hU_nn _ hu0_mem e
        nlinarith
      have hβ0 : minCongestion c U ≤ 0 :=
        minCongestion_le le_rfl hu0_mem fun e => by rw [hu0_zero e, mul_zero]
      have hβ_eq0 : minCongestion c U = 0 := le_antisymm hβ0 hβ_nn
      rw [hβ_eq0]
      simp
    · -- Main case `v0 > 0`.
      simp only [hv0_zero, ↓reduceIte]
      have hv0_pos : (0 : ℚ) < v0 := lt_of_not_ge hv0_zero
      have hv0_r : (0 : ℝ) < (v0 : ℝ) := by exact_mod_cast hv0_pos
      set delta : ℚ := eps / 4
      set M : ℚ := cSum / cMin
      set lo0 : ℚ := v0
      set hi0 : ℚ := M * v0
      set d : ℕ := caps.length - 1
      set r : ℚ := (delta * delta) / ((4 * (caps.length : ℚ)) * cSum)
      set R : ℚ := 1 / cMin
      set par := mkParams d r R []
      set init := initState d R []
      set T : ℕ := (Int.toNat (Rat.floor (M / delta)) + 1).size
      set scale : ℕ := 2 ^ T
      have hdelta_pos : (0 : ℚ) < delta := by dsimp [delta]; linarith
      have hdelta_le : delta ≤ 1 / 4 := by dsimp [delta]; linarith
      have hdelta_r : (0 : ℝ) < (delta : ℝ) := by exact_mod_cast hdelta_pos
      have hdelta_le_r : (delta : ℝ) ≤ 1 / 4 := by
        simpa using (Rat.cast_le (K := ℝ)).mpr hdelta_le
      have h1md_pos : (0 : ℝ) < 1 - (delta : ℝ) := by linarith
      have hM_ge_one : (1 : ℚ) ≤ M := (one_le_div hcMin_pos).mpr hcMin_le_cSum
      have hr_pos : (0 : ℚ) < r := by dsimp [r]; positivity
      have hR_pos : (0 : ℚ) < R := by dsimp [R]; positivity
      have hr_le_R : r ≤ R := by
        have hr_r : (r : ℝ) ≤ (R : ℝ) := by
          have hm_r : (2 : ℝ) ≤ (caps.length : ℝ) := by exact_mod_cast hm2
          have h1 : (delta : ℝ) ^ 2 / (4 * (caps.length : ℝ) * (cSum : ℝ)) ≤ 1 / (cSum : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hcSum_pos_r]
            have hsq_le : (delta : ℝ) ^ 2 ≤ 4 * (caps.length : ℝ) := by
              nlinarith only [hdelta_r, hdelta_le_r, hm_r]
            nlinarith only [hsq_le, hcSum_pos_r]
          have h2 : 1 / (cSum : ℝ) ≤ 1 / (cMin : ℝ) :=
            one_div_le_one_div_of_le hcMin_r (by exact_mod_cast hcMin_le_cSum)
          have hcast_r : (r : ℝ) = (delta : ℝ) ^ 2 / (4 * (caps.length : ℝ) * (cSum : ℝ)) := by
            dsimp [r]; push_cast; ring
          have hcast_R : (R : ℝ) = 1 / (cMin : ℝ) := by dsimp [R]; push_cast; rfl
          linarith
        exact_mod_cast hr_r
      -- Prove `β* ≤ hi0 = M * v0`.
      have hβ_le_hi0 : minCongestion c U ≤ (hi0 : ℝ) := by
        refine minCongestion_le (by positivity) hu0_mem fun e => ?_
        have hu_sum : ((uAp lamUnif).getD e.val 0 : ℝ) ≤ (cSum : ℝ) * (v0 : ℝ) := by
          have hle1 := Finset.single_le_sum (fun i _ =>
            mul_nonneg ((mem_congestionSimplex_iff.mp hlamUnif_simplex).1 i) (hU_nn _ hu0_mem i))
            (Finset.mem_univ e)
          have hlam_e : (lamUnif.getD e.val 0 : ℝ) = 1 / (cSum : ℝ) := by
            simp [lamUnif, List.getD_eq_getElem?_getD, e.isLt]
          rw [hlam_e, one_div_mul_eq_div] at hle1
          rw [← hv0_eq] at hle1
          have h1 := (div_le_iff₀ hcSum_pos_r).mp hle1
          linarith only [h1]
        have hM_mul : c e * (hi0 : ℝ) = (cSum : ℝ) * (v0 : ℝ) * (c e / (cMin : ℝ)) := by
          dsimp [hi0, M]; push_cast; field_simp
        have hc_div : (1 : ℝ) ≤ c e / (cMin : ℝ) := (one_le_div hcMin_r).mpr (hcMin_le_c e)
        have h1 : (cSum : ℝ) * (v0 : ℝ) ≤ (cSum : ℝ) * (v0 : ℝ) * (c e / (cMin : ℝ)) :=
          le_mul_of_one_le_right (by positivity) hc_div
        linarith only [hu_sum, hM_mul, h1]
      -- Construct inscribed ball `B(zStar, r) ⊆ K((1 - δ) β*)`.
      let _ : Nonempty (Fin caps.length) := ⟨⟨0, hm⟩⟩
      obtain ⟨lamStar, hlamStar, hdual_eq⟩ :=
        exists_dual_eq_minCongestion hc_pos_r hU_ne hU_nn hU_poly
      set lamHat : Fin caps.length → ℝ := fun e =>
        (1 - (delta : ℝ) / 2) * lamStar e + ((delta : ℝ) / 2) / (cSum : ℝ)
      have hlamHat_lb : ∀ e : Fin caps.length, ((delta : ℝ) / 2) / (cSum : ℝ) ≤ lamHat e :=
        fun e => by
          have := (mem_congestionSimplex_iff.mp hlamStar).1 e
          dsimp [lamHat]; nlinarith [hdelta_le_r]
      have hlamHat_sum : ∑ e : Fin caps.length, lamHat e * c e = 1 := by
        simp only [lamHat, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
          (mem_congestionSimplex_iff.mp hlamStar).2, mul_one, div_mul_eq_mul_div, ← Finset.sum_div,
          ← hcSum_eq]
        field_simp [hcSum_pos_r.ne']
        ring
      set zStar : Fin d → ℝ := fun j => lamHat ⟨skipIdx eMax j.val, skipIdx_lt heMax j.isLt⟩
      have hball_sub : ∀ τ : ℝ, τ ≤ (1 - (delta : ℝ)) * minCongestion c U →
          {x : Fin d → ℝ | (x - zStar) ⬝ᵥ (x - zStar) ≤ (r : ℝ) ^ 2} ⊆
            dualLevelSet caps heMax U τ := by
        intro τ hτ x hx
        simp only [Set.mem_ofPred_eq] at hx
        have hcomp : ∀ j : Fin d, |x j - zStar j| ≤ (r : ℝ) := fun j => by
          have hle : (x j - zStar j) ^ 2 ≤ (x - zStar) ⬝ᵥ (x - zStar) := by
            simpa [dotProduct, sq] using Finset.single_le_sum
              (fun k _ => mul_self_nonneg (x k - zStar k)) (Finset.mem_univ j)
          have hsq : (x j - zStar j) ^ 2 ≤ (r : ℝ) ^ 2 := hle.trans hx
          rw [← sq_abs] at hsq
          nlinarith [abs_nonneg (x j - zStar j), show (0 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr_pos.le]
        have hr_le_base : (caps.length : ℝ) * (r : ℝ) ≤
          ((delta : ℝ) / 2) * (((delta : ℝ) / 2) / (cSum : ℝ)) := by
          have hcast : (r : ℝ) = (delta : ℝ) ^ 2 / (4 * (caps.length : ℝ) * (cSum : ℝ)) := by
            dsimp [r]; push_cast; ring
          rw [hcast]
          have hm_ne : (caps.length : ℝ) ≠ 0 := by positivity
          have hc_ne : (cSum : ℝ) ≠ 0 := hcSum_pos_r.ne'
          field_simp
          linarith
        have hlamX_close : ∀ e : Fin caps.length,
            |(if h : e.val = eMax then
                (1 - ∑ j : Fin d, (caps.getD (skipIdx eMax j.val) 0 : ℝ) * x j) /
                  (caps.getD eMax 0 : ℝ)
              else x ⟨unskipIdx eMax e.val, unskipIdx_lt heMax e.isLt h⟩) - lamHat e| ≤
            ((delta : ℝ) / 2) * lamHat e := by
          intro e
          by_cases heq : e.val = eMax
          · simp only [heq, dite_true]
            have hhat_max : lamHat e =
                (1 - ∑ j : Fin d, (caps.getD (skipIdx eMax j.val) 0 : ℝ) * zStar j) /
                  (caps.getD eMax 0 : ℝ) := by
              have hs := hlamHat_sum
              rw [sum_fin_split heMax] at hs
              have he_eq : e = ⟨eMax, heMax⟩ := Fin.ext heq
              rw [he_eq]
              have hce : c ⟨eMax, heMax⟩ = (caps.getD eMax 0 : ℝ) := rfl
              rw [hce] at hs
              have hne0 : (caps.getD eMax 0 : ℝ) ≠ 0 := (hc_pos_r ⟨eMax, heMax⟩).ne'
              rw [eq_div_iff hne0]
              have hrest : (∑ j : Fin d, lamHat ⟨skipIdx eMax j.val, skipIdx_lt heMax j.isLt⟩ *
                  c ⟨skipIdx eMax j.val, skipIdx_lt heMax j.isLt⟩) =
                ∑ j : Fin d, (caps.getD (skipIdx eMax j.val) 0 : ℝ) * zStar j := by
                refine Finset.sum_congr rfl fun j _ => by dsimp only [zStar, c]; rw [mul_comm]
              linarith
            nth_rw 1 [hhat_max]
            rw [← sub_div, abs_div]
            have hcMax_pos : (0 : ℝ) < (caps.getD eMax 0 : ℝ) := hc_pos_r ⟨eMax, heMax⟩
            rw [abs_of_pos hcMax_pos, show (1 -
              ∑ j : Fin d, (caps.getD (skipIdx eMax j.val) 0 : ℝ) * x j) -
                (1 - ∑ j : Fin d, (caps.getD (skipIdx eMax j.val) 0 : ℝ) * zStar j) =
                -(∑ j : Fin d, (caps.getD (skipIdx eMax j.val) 0 : ℝ) * (x j - zStar j)) by
              have hsub_sum :
                  (∑ j : Fin d, (caps.getD (skipIdx eMax j.val) 0 : ℝ) * x j) -
                  (∑ j : Fin d, (caps.getD (skipIdx eMax j.val) 0 : ℝ) * zStar j) =
                  ∑ j : Fin d, (caps.getD (skipIdx eMax j.val) 0 : ℝ) * (x j - zStar j) := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun j _ => by ring
              linarith only [hsub_sum],
              abs_neg]
            calc |∑ j : Fin d, (caps.getD (skipIdx eMax j.val) 0 : ℝ) * (x j - zStar j)| /
                  (caps.getD eMax 0 : ℝ)
                ≤ (∑ j : Fin d, |(caps.getD (skipIdx eMax j.val) 0 : ℝ) * (x j - zStar j)|) /
                    (caps.getD eMax 0 : ℝ) :=
                  div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hcMax_pos.le
              _ ≤ (∑ _j : Fin d, (caps.getD eMax 0 : ℝ) * (r : ℝ)) / (caps.getD eMax 0 : ℝ) := by
                  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => ?_) hcMax_pos.le
                  rw [abs_mul, abs_of_pos (hc_pos_r ⟨skipIdx eMax j.val, skipIdx_lt heMax j.isLt⟩)]
                  have hle_j : (caps.getD (skipIdx eMax j.val) 0 : ℝ) ≤ (caps.getD eMax 0 : ℝ) :=
                    Rat.cast_le.mpr (hleMax _ (skipIdx_lt heMax j.isLt))
                  exact mul_le_mul hle_j (hcomp j) (abs_nonneg _) hcMax_pos.le
              _ = (d : ℝ) * (r : ℝ) := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  field_simp [hcMax_pos.ne']
              _ ≤ (caps.length : ℝ) * (r : ℝ) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le caps.length 1)
                    (by exact_mod_cast hr_pos.le)
              _ ≤ ((delta : ℝ) / 2) * (((delta : ℝ) / 2) / (cSum : ℝ)) := hr_le_base
              _ ≤ ((delta : ℝ) / 2) * lamHat e :=
                  mul_le_mul_of_nonneg_left (hlamHat_lb e) (by positivity)
          · simp only [heq, dite_false]
            have hz_eq : zStar ⟨unskipIdx eMax e.val, unskipIdx_lt heMax e.isLt heq⟩ =
                lamHat e := by
              simp [zStar, skipIdx_unskipIdx heq]
            nth_rw 1 [← hz_eq]
            have h1 : (r : ℝ) ≤ (caps.length : ℝ) * (r : ℝ) :=
              le_mul_of_one_le_left (by exact_mod_cast hr_pos.le) (by exact_mod_cast hm)
            exact (hcomp _).trans (h1.trans (hr_le_base.trans
              (mul_le_mul_of_nonneg_left (hlamHat_lb e) (by positivity))))
        have hlamX_ge : ∀ e : Fin caps.length,
            (1 - (delta : ℝ) / 2) * lamHat e ≤
            (if h : e.val = eMax then
              (1 - ∑ j : Fin d, (caps.getD (skipIdx eMax j.val) 0 : ℝ) * x j) /
                (caps.getD eMax 0 : ℝ)
            else x ⟨unskipIdx eMax e.val, unskipIdx_lt heMax e.isLt h⟩) := fun e => by
          have := (abs_le.mp (hlamX_close e)).1
          linarith
        have hx_nn : ∀ j : Fin d, 0 ≤ x j := fun j => by
          have h := hlamX_ge ⟨skipIdx eMax j.val, skipIdx_lt heMax j.isLt⟩
          have hne : skipIdx eMax j.val ≠ eMax := skipIdx_ne
          simp only [hne, dite_false, unskipIdx_skipIdx] at h
          have hhat_nn : 0 ≤ lamHat ⟨skipIdx eMax j.val, skipIdx_lt heMax j.isLt⟩ :=
            (by positivity : (0 : ℝ) ≤ ((delta : ℝ) / 2) / (cSum : ℝ)).trans (hlamHat_lb _)
          have h1md2 : 0 ≤ 1 - (delta : ℝ) / 2 := by linarith [hdelta_le_r]
          nlinarith
        have hx_sum : ∑ j : Fin d, (caps.getD (skipIdx eMax j.val) 0 : ℝ) * x j ≤ 1 := by
          have h := hlamX_ge ⟨eMax, heMax⟩
          simp only [dite_true] at h
          have hhat_nn : 0 ≤ lamHat ⟨eMax, heMax⟩ :=
            (by positivity : (0 : ℝ) ≤ ((delta : ℝ) / 2) / (cSum : ℝ)).trans (hlamHat_lb _)
          have h1md2 : 0 ≤ 1 - (delta : ℝ) / 2 := by linarith [hdelta_le_r]
          have hdiv_nn : 0 ≤ (1 - ∑ j : Fin d, (caps.getD (skipIdx eMax j.val) 0 : ℝ) * x j) /
              (caps.getD eMax 0 : ℝ) := by nlinarith
          have := (div_nonneg_iff.mp hdiv_nn).resolve_right
            (fun hc => not_lt.mpr hc.2 (hc_pos_r ⟨eMax, heMax⟩))
          linarith
        have hcost_ge :
            τ ≤ minLinearCost (fun e : Fin caps.length =>
              if h : e.val = eMax then
                (1 - ∑ j : Fin d, (caps.getD (skipIdx eMax j.val) 0 : ℝ) * x j) /
                  (caps.getD eMax 0 : ℝ)
              else x ⟨unskipIdx eMax e.val, unskipIdx_lt heMax e.isLt h⟩) U := by
          rw [minLinearCost_eq_sInf]
          refine hτ.trans (le_csInf (Set.Nonempty.image _ hU_ne) ?_)
          rintro _ ⟨u, hu, rfl⟩
          have h1 : (1 - (delta : ℝ)) * (∑ e : Fin caps.length, lamStar e * u e) ≤
              ∑ e : Fin caps.length, (if h : e.val = eMax then
                (1 - ∑ j : Fin d, (caps.getD (skipIdx eMax j.val) 0 : ℝ) * x j) /
                  (caps.getD eMax 0 : ℝ)
              else x ⟨unskipIdx eMax e.val, unskipIdx_lt heMax e.isLt h⟩) * u e := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun e _ => ?_
            have hlam_ge : (1 - (delta : ℝ)) * lamStar e ≤
                (1 - (delta : ℝ) / 2) * lamHat e := by
              have hls_nn := (mem_congestionSimplex_iff.mp hlamStar).1 e
              have hsq : (1 - (delta : ℝ)) ≤ (1 - (delta : ℝ) / 2) * (1 - (delta : ℝ) / 2) := by
                nlinarith only [sq_nonneg (delta : ℝ)]
              have h1 : (1 - (delta : ℝ)) * lamStar e ≤
                  (1 - (delta : ℝ) / 2) * ((1 - (delta : ℝ) / 2) * lamStar e) := by
                rw [← mul_assoc]
                exact mul_le_mul_of_nonneg_right hsq hls_nn
              have h2 : 0 ≤ (1 - (delta : ℝ) / 2) * ((delta : ℝ) / 2 / (cSum : ℝ)) := by
                have : 0 ≤ 1 - (delta : ℝ) / 2 := by linarith only [hdelta_le_r]
                positivity
              dsimp [lamHat]
              linarith only [h1, h2]
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hlam_ge.trans (hlamX_ge e)) (hU_nn u hu e)
          have h2 : minCongestion c U ≤ ∑ e : Fin caps.length, lamStar e * u e := by
            rw [← hdual_eq]
            exact minLinearCost_le (mem_congestionSimplex_iff.mp hlamStar).1 hU_nn hu
          exact (mul_le_mul_of_nonneg_left h2 h1md_pos.le).trans h1
        exact ⟨hx_nn, hx_sum, hcost_ge⟩
      -- Outer ball `K(τ) ⊆ B(0, R)`.
      have houter_sub : ∀ τ : ℝ, dualLevelSet caps heMax U τ ⊆
          {x : Fin d → ℝ | (x - toVec d []) ⬝ᵥ (x - toVec d []) ≤ (R : ℝ) ^ 2} := by
        intro τ x hx
        simp only [toVec_nil, sub_zero]
        have hsum_le : ∑ j : Fin d, x j ≤ (R : ℝ) := by
          have h1 : (cMin : ℝ) * (∑ j : Fin d, x j) ≤
              ∑ j : Fin d, (caps.getD (skipIdx eMax j.val) 0 : ℝ) * x j := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right (hcMin_le_c ⟨skipIdx eMax j.val, skipIdx_lt heMax j.isLt⟩)
                (hx.1 j)
          have h2 : (cMin : ℝ) * (∑ j : Fin d, x j) ≤ 1 := h1.trans hx.2.1
          have hcast_R : (R : ℝ) = 1 / (cMin : ℝ) := by dsimp [R]; push_cast; rfl
          rw [hcast_R, le_div_iff₀ hcMin_r, mul_comm]
          exact h2
        have hsq_le : x ⬝ᵥ x ≤ (∑ j : Fin d, x j) ^ 2 := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun k _ => hx.1 k) (Finset.mem_univ j))
              (hx.1 j)
        exact hsq_le.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => hx.1 j) hsum_le 2)
      have hsep_ok : ∀ tau : ℚ,
          IsGeneralizedSepOracle d (dualLevelSet caps heMax U (tau : ℝ))
            (simplexSepOracle caps eMax tau uAp) := fun tau =>
        isGeneralizedSepOracle_simplexSepOracle hm2 heMax hc_pos hU_nn
          (uAp := uAp) (tau := tau) (fun costs hlen hnn => (huAp costs hlen hnn).2.1)
      -- Binary search invariant over `(a, b) : ℕ × ℕ`.
      set step : ℕ × ℕ → ℕ × ℕ := fun ab =>
        let mid := (ab.1 + ab.2) / 2
        let tau := lo0 + ((mid : ℚ) / (scale : ℚ)) * (hi0 - lo0)
        match run par (simplexSepOracle caps eMax tau uAp) init with
        | some _ => (mid, ab.2)
        | none => (ab.1, mid)
      have hbin : ∀ k ≤ T,
          let ab := step^[k] (0, scale)
          ab.1 ≤ ab.2 ∧ ab.2 ≤ scale ∧
          ab.2 - ab.1 = 2 ^ (T - k) ∧
          ((lo0 + ((ab.1 : ℚ) / (scale : ℚ)) * (hi0 - lo0) : ℚ) : ℝ) ≤ α * minCongestion c U ∧
          (1 - (delta : ℝ)) * minCongestion c U ≤
            ((lo0 + ((ab.2 : ℚ) / (scale : ℚ)) * (hi0 - lo0) : ℚ) : ℝ) := by
        intro k hk
        induction k with
        | zero =>
            simp only [Function.iterate_zero_apply, Nat.sub_zero]
            refine ⟨Nat.zero_le _, le_rfl, rfl, ?_, ?_⟩
            · simpa [lo0] using hv0_le
            · have hscale_ne : (scale : ℚ) ≠ 0 := by dsimp [scale]; positivity
              have : lo0 + ((scale : ℚ) / (scale : ℚ)) * (hi0 - lo0) = hi0 := by
                rw [div_self hscale_ne, one_mul, add_sub_cancel]
              rw [this]
              have : (1 - (delta : ℝ)) * minCongestion c U ≤ minCongestion c U := by
                nlinarith [hβ_nn, hdelta_r]
              exact this.trans hβ_le_hi0
        | succ k ih =>
            obtain ⟨hab_le, hb_le, hdiff, hlo_inv, hhi_inv⟩ := ih (Nat.le_of_succ_le hk)
            set ab := step^[k] (0, scale)
            rw [Function.iterate_succ_apply']
            set mid := (ab.1 + ab.2) / 2
            set tau := lo0 + ((mid : ℚ) / (scale : ℚ)) * (hi0 - lo0)
            have hpow_step : 2 ^ (T - k) = 2 * 2 ^ (T - (k + 1)) := by
              rw [show T - k = (T - (k + 1)) + 1 by omega, pow_succ, mul_comm]
            have hmid_sub1 : mid - ab.1 = 2 ^ (T - (k + 1)) := by omega
            have hmid_sub2 : ab.2 - mid = 2 ^ (T - (k + 1)) := by omega
            cases hrun : run par (simplexSepOracle caps eMax tau uAp) init with
            | some z =>
                have hstep_eq : step ab = (mid, ab.2) := by
                  dsimp only [step]; rw [hrun]
                change (step ab).1 ≤ (step ab).2 ∧ (step ab).2 ≤ scale ∧
                  (step ab).2 - (step ab).1 = 2 ^ (T - (k + 1)) ∧
                  ((lo0 + (((step ab).1 : ℚ) / (scale : ℚ)) * (hi0 - lo0) : ℚ) : ℝ) ≤
                    α * minCongestion c U ∧
                  (1 - (delta : ℝ)) * minCongestion c U ≤
                    ((lo0 + (((step ab).2 : ℚ) / (scale : ℚ)) * (hi0 - lo0) : ℚ) : ℝ)
                rw [hstep_eq]
                have hacc := run_eq_some_spec par (simplexSepOracle caps eMax tau uAp) init rfl hrun
                -- `simplexSepOracle = none` implies `z ∈ Δ_c` and `tau ≤ lam(z) · uAp(lam(z))`.
                have htau_le : (tau : ℝ) ≤ α * minCongestion c U := by
                  unfold simplexSepOracle at hacc
                  dsimp only at hacc
                  cases hneg : (List.range (caps.length - 1)).find?
                      (fun j => decide (z.getD j 0 < 0)) with
                  | some j => simp only [hneg] at hacc; simp at hacc
                  | none =>
                      simp only [hneg] at hacc
                      split_ifs at hacc with hs1 hval
                      have hznn : ∀ j < d, 0 ≤ z.getD j 0 := fun j hj => by
                        have := List.find?_eq_none.mp hneg j (List.mem_range.mpr hj)
                        simpa using this
                      set lam := liftSimplex caps eMax z
                      have hlam_len : lam.length = caps.length := by simp [lam, liftSimplex]
                      have hlam_nn : ∀ q ∈ lam, 0 ≤ q := by
                        intro q hq
                        simp only [lam, liftSimplex, List.mem_map, List.mem_range] at hq
                        obtain ⟨i, hi, rfl⟩ := hq
                        split_ifs with hie
                        · refine div_nonneg (sub_nonneg.mpr (not_lt.mp hs1)) ?_
                          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem heMax,
                            Option.getD_some]
                          exact (hc_pos _ (List.getElem_mem heMax)).le
                        · exact hznn _ (unskipIdx_lt heMax hi hie)
                      have hlam_simp : (fun e : Fin caps.length => (lam.getD e.val 0 : ℝ)) ∈
                          congestionSimplex c := by
                        rw [mem_congestionSimplex_iff]
                        refine ⟨fun e => by
                          have hlt : e.val < lam.length := by rw [hlam_len]; exact e.isLt
                          have hmem : lam.getD e.val 0 ∈ lam := by
                            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
                              Option.getD_some]
                            exact List.getElem_mem hlt
                          exact_mod_cast hlam_nn _ hmem, ?_⟩
                        have := liftSimplex_dot_cap heMax (hc_pos_r ⟨eMax, heMax⟩).ne' z
                        simpa [toVec_apply, c] using this
                      obtain ⟨_, _, hu_le⟩ := huAp lam hlam_len hlam_nn
                      have hval_r : (tau : ℝ) ≤ (qDot caps.length lam (uAp lam) : ℝ) := by
                        exact_mod_cast (not_lt.mp hval)
                      have hqdot_eq : (qDot caps.length lam (uAp lam) : ℝ) =
                          ∑ e : Fin caps.length,
                            (lam.getD e.val 0 : ℝ) * ((uAp lam).getD e.val 0 : ℝ) := by
                        rw [toVec_qDot]; simp only [dotProduct, toVec_apply]
                      rw [hqdot_eq] at hval_r
                      exact hval_r.trans (hu_le.trans (mul_le_mul_of_nonneg_left
                        (minLinearCost_le_minCongestion hc_pos_r hlam_simp hU_ne hU_nn)
                        (by linarith)))
                exact ⟨by omega, hb_le, hmid_sub2, htau_le, hhi_inv⟩
            | none =>
                have hstep_eq : step ab = (ab.1, mid) := by
                  dsimp only [step]; rw [hrun]
                change (step ab).1 ≤ (step ab).2 ∧ (step ab).2 ≤ scale ∧
                  (step ab).2 - (step ab).1 = 2 ^ (T - (k + 1)) ∧
                  ((lo0 + (((step ab).1 : ℚ) / (scale : ℚ)) * (hi0 - lo0) : ℚ) : ℝ) ≤
                    α * minCongestion c U ∧
                  (1 - (delta : ℝ)) * minCongestion c U ≤
                    ((lo0 + (((step ab).2 : ℚ) / (scale : ℚ)) * (hi0 - lo0) : ℚ) : ℝ)
                rw [hstep_eq]
                have htau_gt : (1 - (delta : ℝ)) * minCongestion c U ≤ (tau : ℝ) := by
                  by_contra hlt
                  push Not at hlt
                  have hd1 : 1 ≤ d := by omega
                  obtain ⟨z, hz, _⟩ := finds_point_of_ball_subset hd1 hr_pos hr_le_R
                    (hsep_ok tau) (hball_sub (tau : ℝ) hlt.le) (houter_sub (tau : ℝ))
                  rw [hrun] at hz
                  simp at hz
                exact ⟨by omega, by omega, hmid_sub1, hlo_inv, htau_gt⟩
      obtain ⟨hfin_le, _, hfin_diff, hfin_lo, hfin_hi⟩ := hbin T le_rfl
      rw [Nat.sub_self, pow_zero] at hfin_diff
      set final := step^[T] (0, scale)
      set hi : ℚ := lo0 + ((final.2 : ℚ) / (scale : ℚ)) * (hi0 - lo0)
      set lo : ℚ := lo0 + ((final.1 : ℚ) / (scale : ℚ)) * (hi0 - lo0)
      have hscale_gt : (M : ℝ) / (delta : ℝ) < (scale : ℝ) := by
        have hfl : (0 : ℤ) ≤ Rat.floor (M / delta) :=
          Int.floor_nonneg.mpr (div_nonneg (by linarith : (0 : ℚ) ≤ M) hdelta_pos.le)
        have hlt : M / delta < (Rat.floor (M / delta) : ℚ) + 1 := Int.lt_floor_add_one (M / delta)
        set qn : ℕ := Int.toNat (Rat.floor (M / delta)) + 1
        have hqn_gt : (M : ℝ) / (delta : ℝ) < (qn : ℝ) := by
          have hcast : ((qn : ℕ) : ℝ) = ((Rat.floor (M / delta) : ℤ) : ℝ) + 1 := by
            dsimp [qn]; rw [Nat.cast_add, Nat.cast_one]
            exact_mod_cast congrArg (· + (1 : ℤ)) (Int.toNat_of_nonneg hfl)
          rw [hcast]; exact_mod_cast hlt
        have hpow : (qn : ℝ) < (scale : ℝ) := by
          exact_mod_cast Nat.lt_size_self qn
        exact hqn_gt.trans hpow
      have hgap : (hi : ℝ) - (lo : ℝ) ≤ (delta : ℝ) * (v0 : ℝ) := by
        have hdiff_r : ((final.2 : ℝ) - (final.1 : ℝ)) = 1 := by
          have : final.2 = final.1 + 1 := by omega
          rw [this]; push_cast; ring
        have hsub : (hi : ℝ) - (lo : ℝ) = ((1 : ℝ) / (scale : ℝ)) * ((hi0 : ℝ) - (lo0 : ℝ)) := by
          have h1 : (hi : ℝ) - (lo : ℝ) =
              ((final.2 : ℝ) - (final.1 : ℝ)) / (scale : ℝ) * ((hi0 : ℝ) - (lo0 : ℝ)) := by
            dsimp only [hi, lo]
            push_cast
            ring
          rw [h1, hdiff_r]
        rw [hsub]
        have hhi0_sub : (hi0 : ℝ) - (lo0 : ℝ) ≤ (M : ℝ) * (v0 : ℝ) := by
          dsimp only [hi0, lo0]; push_cast; linarith only [hv0_r]
        have hscale_pos : (0 : ℝ) < (scale : ℝ) := by dsimp [scale]; positivity
        have h1 : (M : ℝ) / (scale : ℝ) ≤ (delta : ℝ) := by
          rw [div_le_iff₀ hscale_pos]
          have := (div_lt_iff₀ hdelta_r).mp hscale_gt
          linarith only [this]
        calc (1 / (scale : ℝ)) * ((hi0 : ℝ) - (lo0 : ℝ))
            ≤ (1 / (scale : ℝ)) * ((M : ℝ) * (v0 : ℝ)) :=
              mul_le_mul_of_nonneg_left hhi0_sub (by positivity)
          _ = ((M : ℝ) / (scale : ℝ)) * (v0 : ℝ) := by ring
          _ ≤ (delta : ℝ) * (v0 : ℝ) := mul_le_mul_of_nonneg_right h1 hv0_r.le
      have hlb : minCongestion c U ≤ ((hi / (1 - delta) : ℚ) : ℝ) := by
        rw [Rat.cast_div, Rat.cast_sub, Rat.cast_one, le_div_iff₀ h1md_pos]
        linarith only [hfin_hi]
      have hub : ((hi / (1 - delta) : ℚ) : ℝ) ≤ (1 + (eps : ℝ)) * α * minCongestion c U := by
        rw [Rat.cast_div, Rat.cast_sub, Rat.cast_one, div_le_iff₀ h1md_pos]
        have hhi_le : (hi : ℝ) ≤ (1 + (delta : ℝ)) * α * minCongestion c U := by
          have hv0_le' : (v0 : ℝ) ≤ α * minCongestion c U := hv0_le
          nlinarith only [hgap, hfin_lo, hv0_le', hdelta_r]
        have hratio : (1 + (delta : ℝ)) ≤ (1 + (eps : ℝ)) * (1 - (delta : ℝ)) := by
          have hde : (delta : ℝ) = (eps : ℝ) / 4 := by dsimp only [delta]; push_cast; rfl
          have he1 : (eps : ℝ) ≤ 1 := by exact_mod_cast heps_le
          have he0 : (0 : ℝ) < (eps : ℝ) := by exact_mod_cast heps_pos
          rw [hde]; nlinarith only [he1, he0]
        have hαβ : 0 ≤ α * minCongestion c U := mul_nonneg (by linarith only [hα]) hβ_nn
        calc (hi : ℝ) ≤ (1 + (delta : ℝ)) * (α * minCongestion c U) := by linarith only [hhi_le]
          _ ≤ ((1 + (eps : ℝ)) * (1 - (delta : ℝ))) * (α * minCongestion c U) :=
              mul_le_mul_of_nonneg_right hratio hαβ
          _ = (1 + (eps : ℝ)) * α * minCongestion c U * (1 - (delta : ℝ)) := by ring
      exact ⟨hlb, hub⟩


end RobustNetwork

end PaperLib
