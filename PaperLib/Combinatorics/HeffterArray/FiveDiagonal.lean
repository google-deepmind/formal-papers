module

public import PaperLib.Combinatorics.HeffterArray.Defs

import Mathlib.Tactic.Ring

/-!
# Five-Diagonal Relative Heffter Arrays `H_5(n; 5)` for `n ≡ 3 (mod 4)`

Explicit construction of integer relative Heffter arrays `H_5(n; 5)` over `ZMod (10 * n + 5)`
(represented in `Option ℤ` via `IsIntRelativeHeffterArrayInt n 5 5`) for every `n ≥ 7` with
`n % 4 = 3`:
- An explicit `7 × 7` base array `heffter5Order7` supported on the five diagonals
  `c - r ∈ {0, 1, 2, 3, 4}` in `Fin 7`.
- A uniform five-diagonal formula `heffter5Mod3 n` for `n = 4 * m + 3` (`m = (n - 3) / 4 ≥ 2`,
  i.e., `11 ≤ n`) supported on the five pairwise distinct diagonals
  `{0, 1, ⟨m, _⟩, -1, -⟨m, _⟩}` in `Fin n`.

## Main declarations

- `HeffterArray.heffter5Order7`, `HeffterArray.heffter5Order7_mem_diags`,
  `HeffterArray.isIntRelativeHeffterArrayInt_heffter5Order7`:
  explicit `7 × 7` integer relative Heffter array `H_5(7; 5)` and its verification.
- `HeffterArray.heffter5Mod3`, `HeffterArray.heffter5Mod3_seven`,
  `HeffterArray.heffter5Mod3_mem_diags`, `HeffterArray.rowCount_heffter5Mod3`,
  `HeffterArray.colCount_heffter5Mod3`, `HeffterArray.rowSum_heffter5Mod3`,
  `HeffterArray.colSum_heffter5Mod3`, `HeffterArray.supportFinset_heffter5Mod3`,
  `HeffterArray.isIntRelativeHeffterArrayInt_heffter5Mod3`,
  `HeffterArray.isIntRelativeHeffterArray_heffter5Mod3`:
  general five-diagonal construction of `H_5(n; 5)` for `n % 4 = 3`, `7 ≤ n`, and its
  verification.

## References

* Lorenzo Mella, *Completing the Existence Problem for Integer Relative Heffter Arrays
  $\mathrm{H}_k(n;k)$*, arXiv:2609.24399 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace HeffterArray
open scoped Finset

/-! ### Explicit order-7 base array `H_5(7; 5)` -/

section Order7

/-- Explicit `7 × 7` integer relative Heffter array `H_5(7; 5)` supported on the five diagonals
`c - r ∈ {0, 1, 2, 3, 4}` in `Fin 7`. -/
def heffter5Order7 (r c : Fin 7) : Option ℤ :=
  match r.val, (c - r).val with
  | 0, 0 => some 2    | 0, 1 => some 4    | 0, 2 => some (-18)
  | 0, 3 => some (-22)| 0, 4 => some 34
  | 1, 0 => some (-31)| 1, 1 => some 26   | 1, 2 => some 13
  | 1, 3 => some (-36)| 1, 4 => some 28
  | 2, 0 => some 3    | 2, 1 => some (-7) | 2, 2 => some 19
  | 2, 3 => some 5    | 2, 4 => some (-20)
  | 3, 0 => some 37   | 3, 1 => some (-16)| 3, 2 => some 8
  | 3, 3 => some (-35)| 3, 4 => some 6
  | 4, 0 => some (-1) | 4, 1 => some (-17)| 4, 2 => some 32
  | 4, 3 => some (-23)| 4, 4 => some 9
  | 5, 0 => some (-24)| 5, 1 => some 33   | 5, 2 => some 27
  | 5, 3 => some (-11)| 5, 4 => some (-25)
  | 6, 0 => some (-10)| 6, 1 => some (-12)| 6, 2 => some 29
  | 6, 3 => some 14   | 6, 4 => some (-21)
  | _, _ => none

lemma heffter5Order7_def (r c : Fin 7) :
    heffter5Order7 r c =
      match r.val, (c - r).val with
      | 0, 0 => some 2    | 0, 1 => some 4    | 0, 2 => some (-18)
      | 0, 3 => some (-22)| 0, 4 => some 34
      | 1, 0 => some (-31)| 1, 1 => some 26   | 1, 2 => some 13
      | 1, 3 => some (-36)| 1, 4 => some 28
      | 2, 0 => some 3    | 2, 1 => some (-7) | 2, 2 => some 19
      | 2, 3 => some 5    | 2, 4 => some (-20)
      | 3, 0 => some 37   | 3, 1 => some (-16)| 3, 2 => some 8
      | 3, 3 => some (-35)| 3, 4 => some 6
      | 4, 0 => some (-1) | 4, 1 => some (-17)| 4, 2 => some 32
      | 4, 3 => some (-23)| 4, 4 => some 9
      | 5, 0 => some (-24)| 5, 1 => some 33   | 5, 2 => some 27
      | 5, 3 => some (-11)| 5, 4 => some (-25)
      | 6, 0 => some (-10)| 6, 1 => some (-12)| 6, 2 => some 29
      | 6, 3 => some 14   | 6, 4 => some (-21)
      | _, _ => none := rfl

/-- Proof that `heffter5Order7` is an integer relative Heffter array `H_5(7; 5)`. -/
theorem isIntRelativeHeffterArrayInt_heffter5Order7 :
    IsIntRelativeHeffterArrayInt 7 5 5 heffter5Order7 :=
  isIntRelativeHeffterArrayInt_of_bool (by decide)

/-- Every filled cell `(r, c)` of `heffter5Order7` lies on one of the five diagonals
`c - r ∈ {0, 1, 2, 3, 4}` in `Fin 7`. -/
theorem heffter5Order7_mem_diags {r c : Fin 7} (h : (heffter5Order7 r c).isSome) :
    c - r ∈ ({0, 1, 2, 3, 4} : Finset (Fin 7)) := by
  revert r c h; decide

@[simp] lemma rowCount_heffter5Order7 (r : Fin 7) : rowCount heffter5Order7 r = 5 :=
  isIntRelativeHeffterArrayInt_heffter5Order7.2.2.1 r

@[simp] lemma colCount_heffter5Order7 (c : Fin 7) : colCount heffter5Order7 c = 5 :=
  isIntRelativeHeffterArrayInt_heffter5Order7.2.2.2.1 c

@[simp] lemma rowSum_heffter5Order7 (r : Fin 7) : rowSum heffter5Order7 r = 0 :=
  isIntRelativeHeffterArrayInt_heffter5Order7.2.2.2.2.2.2.1 r

@[simp] lemma colSum_heffter5Order7 (c : Fin 7) : colSum heffter5Order7 c = 0 :=
  isIntRelativeHeffterArrayInt_heffter5Order7.2.2.2.2.2.2.2 c

@[simp] lemma supportFinset_heffter5Order7 :
    supportFinset heffter5Order7 = allowedSupport 7 5 5 :=
  isIntRelativeHeffterArrayInt_heffter5Order7.2.2.2.2.2.1

end Order7

/-! ### General five-diagonal construction `H_5(n; 5)` for `n ≡ 3 (mod 4)` -/

section Mod3

/-- Five-diagonal integer relative Heffter array `H_5(n; 5)` for `n % 4 = 3` and `7 ≤ n`,
returning `heffter5Order7` at `n = 7`, the general five-diagonal array for `11 ≤ n`, and `none`
elsewhere. -/
def heffter5Mod3 (n : ℕ) : Fin n → Fin n → Option ℤ :=
  if hn7 : n = 7 then
    hn7 ▸ heffter5Order7
  else if h11 : 11 ≤ n ∧ n % 4 = 3 then
    have hv : NeZero n := ⟨by omega⟩
    fun r c ↦
      let m := (n - 3) / 4
      let dm : Fin n := ⟨m, by omega⟩
      let d := c - r
      let p0r : ℤ :=
        if r.val % 2 = 0 then ((2 * m + 2 + r.val / 2 : ℕ) : ℤ) else ((1 + r.val / 2 : ℕ) : ℤ)
      let p1r : ℤ :=
        if r.val % 2 = 0 then ((1 + r.val / 2 : ℕ) : ℤ) else ((2 * m + 3 + r.val / 2 : ℕ) : ℤ)
      let p2r : ℤ := (((r.val + m + 1) % n : ℕ) : ℤ) + 1
      let p3r : ℤ := (((r.val + 2 * m + 1) % n : ℕ) : ℤ) + 1
      let d0r : ℤ := p0r + p1r - p2r - p3r
      if d = 0 then some d0r
      else if d = -1 then some (-(2 * (n : ℤ) + 1 + p0r))
      else if d = 1 then some (-(3 * (n : ℤ) + 1 + p1r))
      else if d = -dm then some ((n : ℤ) + p2r)
      else if d = dm then some (4 * (n : ℤ) + 2 + p3r)
      else none
  else
    fun _ _ ↦ none

lemma heffter5Mod3_def (n : ℕ) :
    heffter5Mod3 n =
      if hn7 : n = 7 then
        hn7 ▸ heffter5Order7
      else if h11 : 11 ≤ n ∧ n % 4 = 3 then
        have hv : NeZero n := ⟨by omega⟩
        fun r c ↦
          let m := (n - 3) / 4
          let dm : Fin n := ⟨m, by omega⟩
          let d := c - r
          let p0r : ℤ :=
            if r.val % 2 = 0 then ((2 * m + 2 + r.val / 2 : ℕ) : ℤ) else ((1 + r.val / 2 : ℕ) : ℤ)
          let p1r : ℤ :=
            if r.val % 2 = 0 then ((1 + r.val / 2 : ℕ) : ℤ) else ((2 * m + 3 + r.val / 2 : ℕ) : ℤ)
          let p2r : ℤ := (((r.val + m + 1) % n : ℕ) : ℤ) + 1
          let p3r : ℤ := (((r.val + 2 * m + 1) % n : ℕ) : ℤ) + 1
          let d0r : ℤ := p0r + p1r - p2r - p3r
          if d = 0 then some d0r
          else if d = -1 then some (-(2 * (n : ℤ) + 1 + p0r))
          else if d = 1 then some (-(3 * (n : ℤ) + 1 + p1r))
          else if d = -dm then some ((n : ℤ) + p2r)
          else if d = dm then some (4 * (n : ℤ) + 2 + p3r)
          else none
      else
        fun _ _ ↦ none := rfl

@[simp] lemma heffter5Mod3_seven : heffter5Mod3 7 = heffter5Order7 := by
  rw [heffter5Mod3_def, dite_eq_left_of_eq_true (eq_true rfl)]

private lemma mul_four_add_three_eq {n : ℕ} (hn4 : n % 4 = 3) :
    4 * ((n - 3) / 4) + 3 = n := by
  have hdiv := Nat.div_add_mod n 4
  have hsub : n - 3 = 4 * (n / 4) := by omega
  have hq : (n - 3) / 4 = n / 4 := by
    rw [hsub, Nat.mul_div_right _ (by decide)]
  omega

private def p0 (n : ℕ) (r : Fin n) : ℤ :=
  let m := (n - 3) / 4
  if r.val % 2 = 0 then ((2 * m + 2 + r.val / 2 : ℕ) : ℤ) else ((1 + r.val / 2 : ℕ) : ℤ)

private def p1 (n : ℕ) (r : Fin n) : ℤ :=
  let m := (n - 3) / 4
  if r.val % 2 = 0 then ((1 + r.val / 2 : ℕ) : ℤ) else ((2 * m + 3 + r.val / 2 : ℕ) : ℤ)

private def p2 (n : ℕ) (r : Fin n) : ℤ :=
  (((r.val + (n - 3) / 4 + 1) % n : ℕ) : ℤ) + 1

private def p3 (n : ℕ) (r : Fin n) : ℤ :=
  (((r.val + 2 * ((n - 3) / 4) + 1) % n : ℕ) : ℤ) + 1

private def d0 (n : ℕ) (r : Fin n) : ℤ := p0 n r + p1 n r - p2 n r - p3 n r

private def diagVal (n : ℕ) [NeZero n] (r d : Fin n) : Option ℤ :=
  let m := (n - 3) / 4
  let dm : Fin n := ⟨m, by have := r.pos; omega⟩
  if d = 0 then some (d0 n r)
  else if d = -1 then some (-(2 * (n : ℤ) + 1 + p0 n r))
  else if d = 1 then some (-(3 * (n : ℤ) + 1 + p1 n r))
  else if d = -dm then some ((n : ℤ) + p2 n r)
  else if d = dm then some (4 * (n : ℤ) + 2 + p3 n r)
  else none

private lemma heffter5Mod3_eq_diagVal {n : ℕ} [NeZero n] (hn11 : 11 ≤ n) (hn4 : n % 4 = 3)
    (r c : Fin n) : heffter5Mod3 n r c = diagVal n r (c - r) := by
  have hne7 : n ≠ 7 := by omega
  rw [heffter5Mod3_def, dite_eq_right_of_eq_false (eq_false hne7),
    dite_eq_left_of_eq_true (eq_true (And.intro hn11 hn4))]
  rfl

private lemma fin_val_one_of_one_lt {n : ℕ} [NeZero n] (hn : 1 < n) :
    (1 : Fin n).val = 1 := by
  change (1 % n : ℕ) = 1
  exact Nat.mod_eq_of_lt hn

private lemma diag_ne_of_nodup {n : ℕ} [NeZero n] (hn11 : 11 ≤ n) (hn4 : n % 4 = 3) :
    let dm : Fin n := ⟨(n - 3) / 4, by omega⟩
    (0 : Fin n) ≠ -1 ∧ (0 : Fin n) ≠ 1 ∧ (0 : Fin n) ≠ -dm ∧ (0 : Fin n) ≠ dm ∧
      (-1 : Fin n) ≠ 1 ∧ (-1 : Fin n) ≠ -dm ∧ (-1 : Fin n) ≠ dm ∧
      (1 : Fin n) ≠ -dm ∧ (1 : Fin n) ≠ dm ∧ (-dm : Fin n) ≠ dm := by
  have hm_eq := mul_four_add_three_eq hn4
  have h0 : (0 : Fin n).val = 0 := Fin.val_zero n
  have h1 : (1 : Fin n).val = 1 := fin_val_one_of_one_lt (by omega)
  have h1ne0 : (1 : Fin n) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h; rw [h1, h0] at hv; omega
  have hdmne0 : (⟨(n - 3) / 4, by omega⟩ : Fin n) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h; rw [h0] at hv; dsimp at hv; omega
  have hm1 : (-1 : Fin n).val = n - 1 := by
    rw [Fin.val_neg]
    split_ifs with h
    · exact absurd h h1ne0
    · rw [h1]
  have hmdm : (-⟨(n - 3) / 4, by omega⟩ : Fin n).val = n - (n - 3) / 4 := by
    rw [Fin.val_neg]
    split_ifs with h
    · exact absurd h hdmne0
    · rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact fun h ↦ by
      have hval := congrArg Fin.val h
      simp only [h0, h1, hm1, hmdm] at hval
      omega

private lemma diag_list_nodup {n : ℕ} [NeZero n] (hn11 : 11 ≤ n) (hn4 : n % 4 = 3) :
    ([0, 1, ⟨(n - 3) / 4, by omega⟩, -⟨(n - 3) / 4, by omega⟩, -1] : List (Fin n)).Nodup := by
  obtain ⟨h0m1, h01, h0mdm, h0dm, hm11, hm1mdm, hm1dm, h1mdm, h1dm, hmdmdm⟩ :=
    diag_ne_of_nodup hn11 hn4
  simp [h01, h0dm, h0mdm, h0m1, h1dm, h1mdm, hm11.symm, hmdmdm.symm, hm1dm.symm, hm1mdm.symm]

private lemma diag_finset_card {n : ℕ} [NeZero n] (hn11 : 11 ≤ n) (hn4 : n % 4 = 3) :
    #({0, 1, ⟨(n - 3) / 4, by omega⟩, -1, -⟨(n - 3) / 4, by omega⟩} : Finset (Fin n)) = 5 := by
  have hnodup := diag_list_nodup hn11 hn4
  let dm : Fin n := ⟨(n - 3) / 4, by omega⟩
  have heq : ({0, 1, dm, -1, -dm} : Finset (Fin n)) =
      ([0, 1, dm, -dm, -1] : List (Fin n)).toFinset := by
    ext d; simp [or_comm, or_left_comm]
  rw [heq, List.toFinset_card_of_nodup hnodup]; rfl

private lemma diagVal_zero {n : ℕ} [NeZero n] (r : Fin n) :
    diagVal n r 0 = some (d0 n r) := by
  simp [diagVal]

private lemma diagVal_neg_one {n : ℕ} [NeZero n] (hn11 : 11 ≤ n) (hn4 : n % 4 = 3) (r : Fin n) :
    diagVal n r (-1) = some (-(2 * (n : ℤ) + 1 + p0 n r)) := by
  obtain ⟨h0m1, _⟩ := diag_ne_of_nodup hn11 hn4
  simp [diagVal, h0m1.symm]

private lemma diagVal_one {n : ℕ} [NeZero n] (hn11 : 11 ≤ n) (hn4 : n % 4 = 3) (r : Fin n) :
    diagVal n r 1 = some (-(3 * (n : ℤ) + 1 + p1 n r)) := by
  obtain ⟨_, h01, _, _, hm11, _⟩ := diag_ne_of_nodup hn11 hn4
  simp [diagVal, h01.symm, hm11.symm]

private lemma diagVal_neg_dm {n : ℕ} [NeZero n] (hn11 : 11 ≤ n) (hn4 : n % 4 = 3) (r : Fin n) :
    diagVal n r (-⟨(n - 3) / 4, by omega⟩) = some ((n : ℤ) + p2 n r) := by
  obtain ⟨_, _, h0mdm, _, _, hm1mdm, _, h1mdm, _⟩ := diag_ne_of_nodup hn11 hn4
  simp [diagVal, h0mdm.symm, hm1mdm.symm, h1mdm.symm]

private lemma diagVal_dm {n : ℕ} [NeZero n] (hn11 : 11 ≤ n) (hn4 : n % 4 = 3) (r : Fin n) :
    diagVal n r ⟨(n - 3) / 4, by omega⟩ = some (4 * (n : ℤ) + 2 + p3 n r) := by
  obtain ⟨_, _, _, h0dm, _, _, hm1dm, _, h1dm, hmdmdm⟩ := diag_ne_of_nodup hn11 hn4
  simp [diagVal, h0dm.symm, hm1dm.symm, h1dm.symm, hmdmdm.symm]

private lemma diagVal_isSome_iff {n : ℕ} [NeZero n] (r d : Fin n) :
    (diagVal n r d).isSome ↔
      d ∈ ({0, 1, ⟨(n - 3) / 4, by have := r.pos; omega⟩, -1,
        -⟨(n - 3) / 4, by have := r.pos; omega⟩} : Finset (Fin n)) := by
  simp only [diagVal, Finset.mem_insert, Finset.mem_singleton]
  split_ifs with h0 hm1 h1 hmdm hdm <;> simp_all

/-- Every filled cell `(r, c)` of `heffter5Mod3 n` (`11 ≤ n`, `n % 4 = 3`) lies on one of the
five diagonals `0`, `1`, `⟨(n - 3) / 4, _⟩`, `-1`, `-⟨(n - 3) / 4, _⟩` in `Fin n`. -/
theorem heffter5Mod3_mem_diags {n : ℕ} [NeZero n] (hn11 : 11 ≤ n) (hn4 : n % 4 = 3)
    {r c : Fin n} (h : (heffter5Mod3 n r c).isSome) :
    c - r ∈ ({0, 1, ⟨(n - 3) / 4, by omega⟩, -1, -⟨(n - 3) / 4, by omega⟩} : Finset (Fin n)) := by
  rw [heffter5Mod3_eq_diagVal hn11 hn4] at h
  exact (diagVal_isSome_iff r (c - r)).mp h

private lemma p0_add_p1 {n : ℕ} (hn4 : n % 4 = 3) (c : Fin n) :
    p0 n c + p1 n c = 2 * (((n - 3) / 4 : ℕ) : ℤ) + 3 + (c.val : ℤ) := by
  have hm_eq := mul_four_add_three_eq hn4
  simp only [p0, p1]
  split_ifs <;> omega

private lemma p0_add_one_add_p1_sub_one {n : ℕ} [NeZero n] (hn11 : 11 ≤ n) (hn4 : n % 4 = 3)
    (c : Fin n) :
    p0 n (c + 1) + p1 n (c - 1) = 2 * (((n - 3) / 4 : ℕ) : ℤ) + 3 + (c.val : ℤ) := by
  have hm_eq := mul_four_add_three_eq hn4
  have hc_lt := c.isLt
  have h1 : (1 : Fin n).val = 1 := fin_val_one_of_one_lt (by omega)
  have hadd : (c + 1).val = (c.val + 1) % n := by rw [Fin.val_add, h1]
  have hsub : (c - 1).val = (n - 1 + c.val) % n := by rw [Fin.val_sub, h1]
  simp only [p0, p1, hadd, hsub]
  clear hadd hsub h1
  generalize (n - 3) / 4 = m at *
  generalize c.val = k at *
  clear c; subst hm_eq
  rcases eq_or_ne k 0 with rfl | hk0
  · have hmod1 : (0 + 1) % (4 * m + 3) = 1 := Nat.mod_eq_of_lt (by omega)
    have hmod2 : (4 * m + 3 - 1 + 0) % (4 * m + 3) = 4 * m + 2 := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hpar : (4 * m + 2) % 2 = 0 := by omega
    have hdiv : (4 * m + 2) / 2 = 2 * m + 1 := by omega
    rw [hmod1, hmod2, hpar, hdiv]
    norm_num
    ring
  · rcases eq_or_ne k (4 * m + 2) with rfl | hkn
    · have hmod1 : (4 * m + 2 + 1) % (4 * m + 3) = 0 := by
        rw [show 4 * m + 2 + 1 = 4 * m + 3 by omega, Nat.mod_self]
      have hmod2 : (4 * m + 3 - 1 + (4 * m + 2)) % (4 * m + 3) = 4 * m + 1 := by
        rw [show 4 * m + 3 - 1 + (4 * m + 2) = (4 * m + 3) + (4 * m + 1) by omega,
          Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod1, hmod2]
      split_ifs <;> omega
    · have hmod1 : (k + 1) % (4 * m + 3) = k + 1 := Nat.mod_eq_of_lt (by omega)
      have hmod2 : (4 * m + 3 - 1 + k) % (4 * m + 3) = k - 1 := by
        rw [show 4 * m + 3 - 1 + k = (4 * m + 3) + (k - 1) by omega, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod1, hmod2]
      split_ifs <;> omega

private lemma p2_add_m {n : ℕ} (hn4 : n % 4 = 3) (c : Fin n) :
    p2 n (c + ⟨(n - 3) / 4, by have := mul_four_add_three_eq hn4; omega⟩) = p3 n c := by
  simp only [p2, p3, Fin.val_add]
  congr 2
  rw [Nat.add_assoc, Nat.mod_add_mod]
  congr 1
  omega

private lemma p3_sub_m {n : ℕ} [NeZero n] (hn4 : n % 4 = 3) (c : Fin n) :
    p3 n (c - ⟨(n - 3) / 4, by have := mul_four_add_three_eq hn4; omega⟩) = p2 n c := by
  have h := p2_add_m hn4 (c - ⟨(n - 3) / 4, by have := mul_four_add_three_eq hn4; omega⟩)
  rw [sub_add_cancel] at h
  exact h.symm

private lemma rowCount_heffter5Mod3_large {n : ℕ} (hn11 : 11 ≤ n) (hn4 : n % 4 = 3)
    (r : Fin n) : rowCount (heffter5Mod3 n) r = 5 := by
  have hv : NeZero n := ⟨by omega⟩
  rw [rowCount_def]
  let S : Finset (Fin n) := {0, 1, ⟨(n - 3) / 4, by omega⟩, -1, -⟨(n - 3) / 4, by omega⟩}
  have heq : (Finset.univ.filter fun c ↦ (heffter5Mod3 n r c).isSome) =
      S.image (fun d ↦ d + r) := by
    ext c
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      heffter5Mod3_eq_diagVal hn11 hn4, diagVal_isSome_iff]
    exact ⟨fun h ↦ ⟨c - r, h, sub_add_cancel c r⟩,
      fun ⟨d, hd, hdc⟩ ↦ by subst hdc; simpa only [add_sub_cancel_right] using hd⟩
  rw [heq, Finset.card_image_of_injective _ (add_left_injective r)]
  exact diag_finset_card hn11 hn4

private lemma colCount_heffter5Mod3_large {n : ℕ} (hn11 : 11 ≤ n) (hn4 : n % 4 = 3)
    (c : Fin n) : colCount (heffter5Mod3 n) c = 5 := by
  have hv : NeZero n := ⟨by omega⟩
  rw [colCount_def]
  let S : Finset (Fin n) := {0, 1, ⟨(n - 3) / 4, by omega⟩, -1, -⟨(n - 3) / 4, by omega⟩}
  have heq : (Finset.univ.filter fun r ↦ (heffter5Mod3 n r c).isSome) =
      S.image (fun d ↦ c - d) := by
    ext r
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      heffter5Mod3_eq_diagVal hn11 hn4, diagVal_isSome_iff]
    exact ⟨fun h ↦ ⟨c - r, h, sub_sub_cancel c r⟩,
      fun ⟨d, hd, hdr⟩ ↦ by subst hdr; simpa only [sub_sub_cancel] using hd⟩
  rw [heq, Finset.card_image_of_injective _ (sub_right_injective (b := c))]
  exact diag_finset_card hn11 hn4

private lemma sum_five_diags_eq {n : ℕ} [NeZero n] (hn11 : 11 ≤ n) (hn4 : n % 4 = 3)
    (f : Fin n → Option ℤ)
    (hf : ∀ d, f d = none ↔ d ∉
      ({0, -1, 1, -⟨(n - 3) / 4, by omega⟩, ⟨(n - 3) / 4, by omega⟩} : Finset (Fin n))) :
    let dm : Fin n := ⟨(n - 3) / 4, by omega⟩
    ∑ d : Fin n, (f d).getD 0 = (f 0).getD 0 + (f (-1)).getD 0 + (f 1).getD 0 +
      (f (-dm)).getD 0 + (f dm).getD 0 := by
  dsimp only
  let dm : Fin n := ⟨(n - 3) / 4, by omega⟩
  let S : Finset (Fin n) := {0, -1, 1, -dm, dm}
  have hsub : ∑ d : Fin n, (f d).getD 0 = ∑ d ∈ S, (f d).getD 0 := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun d _ hdS ↦ ?_).symm
    rw [(hf d).mpr hdS]; rfl
  rw [hsub]
  obtain ⟨h0m1, h01, h0mdm, h0dm, hm11, hm1mdm, hm1dm, h1mdm, h1dm, hmdmdm⟩ :=
    diag_ne_of_nodup hn11 hn4
  have hmem0 : (0 : Fin n) ∉ ({-1, 1, -dm, dm} : Finset (Fin n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h0m1, h01, h0mdm, h0dm⟩
  have hmem1 : (-1 : Fin n) ∉ ({1, -dm, dm} : Finset (Fin n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hm11, hm1mdm, hm1dm⟩
  have hmem2 : (1 : Fin n) ∉ ({-dm, dm} : Finset (Fin n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h1mdm, h1dm⟩
  have hmem3 : (-dm : Fin n) ∉ ({dm} : Finset (Fin n)) := by
    simp only [Finset.mem_singleton]
    exact hmdmdm
  rw [Finset.sum_insert hmem0, Finset.sum_insert hmem1, Finset.sum_insert hmem2,
    Finset.sum_insert hmem3, Finset.sum_singleton]
  dsimp only [dm]
  ring

private lemma diagVal_eq_none_iff {n : ℕ} [NeZero n] (r d : Fin n) :
    diagVal n r d = none ↔
      d ∉ ({0, -1, 1, -⟨(n - 3) / 4, by have := r.pos; omega⟩,
        ⟨(n - 3) / 4, by have := r.pos; omega⟩} : Finset (Fin n)) := by
  rw [← Option.not_isSome_iff_eq_none, diagVal_isSome_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

private lemma rowSum_heffter5Mod3_large {n : ℕ} (hn11 : 11 ≤ n) (hn4 : n % 4 = 3)
    (r : Fin n) : rowSum (heffter5Mod3 n) r = 0 := by
  have hv : NeZero n := ⟨by omega⟩
  rw [rowSum_def]
  have hreindex : ∑ c : Fin n, (heffter5Mod3 n r c).getD 0 =
      ∑ d : Fin n, (diagVal n r d).getD 0 := by
    refine Fintype.sum_equiv (Equiv.subRight r) _ _ fun c ↦ ?_
    simp [heffter5Mod3_eq_diagVal hn11 hn4]
  rw [hreindex, sum_five_diags_eq hn11 hn4 (diagVal n r) (diagVal_eq_none_iff r)]
  rw [diagVal_zero, diagVal_neg_one hn11 hn4, diagVal_one hn11 hn4,
    diagVal_neg_dm hn11 hn4, diagVal_dm hn11 hn4]
  simp only [Option.getD_some, d0]
  ring

private lemma colSum_heffter5Mod3_large {n : ℕ} (hn11 : 11 ≤ n) (hn4 : n % 4 = 3)
    (c : Fin n) : colSum (heffter5Mod3 n) c = 0 := by
  have hv : NeZero n := ⟨by omega⟩
  rw [colSum_def]
  have hreindex : ∑ r : Fin n, (heffter5Mod3 n r c).getD 0 =
      ∑ d : Fin n, (diagVal n (c - d) d).getD 0 := by
    refine Fintype.sum_equiv (Equiv.subLeft c) _ _ fun r ↦ ?_
    simp [heffter5Mod3_eq_diagVal hn11 hn4]
  rw [hreindex, sum_five_diags_eq hn11 hn4 (fun d ↦ diagVal n (c - d) d)
    (fun d ↦ diagVal_eq_none_iff (c - d) d)]
  rw [diagVal_zero, diagVal_neg_one hn11 hn4, diagVal_one hn11 hn4,
    diagVal_neg_dm hn11 hn4, diagVal_dm hn11 hn4]
  simp only [Option.getD_some, sub_zero, sub_neg_eq_add, d0]
  have hp01 := p0_add_p1 hn4 c
  have hp01' := p0_add_one_add_p1_sub_one hn11 hn4 c
  have hp2 := p2_add_m hn4 c
  have hp3 := p3_sub_m hn4 c
  omega

/-- Row count of `heffter5Mod3 n` is `5` for every `n` with `n % 4 = 3` and `7 ≤ n`. -/
@[simp] theorem rowCount_heffter5Mod3 {n : ℕ} (hn4 : n % 4 = 3) (hn7 : 7 ≤ n) (r : Fin n) :
    rowCount (heffter5Mod3 n) r = 5 := by
  rcases eq_or_ne n 7 with rfl | hne7
  · simp [rowCount_heffter5Order7 r]
  · exact rowCount_heffter5Mod3_large (by omega) hn4 r

/-- Column count of `heffter5Mod3 n` is `5` for every `n` with `n % 4 = 3` and `7 ≤ n`. -/
@[simp] theorem colCount_heffter5Mod3 {n : ℕ} (hn4 : n % 4 = 3) (hn7 : 7 ≤ n) (c : Fin n) :
    colCount (heffter5Mod3 n) c = 5 := by
  rcases eq_or_ne n 7 with rfl | hne7
  · simp [colCount_heffter5Order7 c]
  · exact colCount_heffter5Mod3_large (by omega) hn4 c

/-- Row sum of `heffter5Mod3 n` is `0` for every `n` with `n % 4 = 3` and `7 ≤ n`. -/
@[simp] theorem rowSum_heffter5Mod3 {n : ℕ} (hn4 : n % 4 = 3) (hn7 : 7 ≤ n) (r : Fin n) :
    rowSum (heffter5Mod3 n) r = 0 := by
  rcases eq_or_ne n 7 with rfl | hne7
  · simp [rowSum_heffter5Order7 r]
  · exact rowSum_heffter5Mod3_large (by omega) hn4 r

/-- Column sum of `heffter5Mod3 n` is `0` for every `n` with `n % 4 = 3` and `7 ≤ n`. -/
@[simp] theorem colSum_heffter5Mod3 {n : ℕ} (hn4 : n % 4 = 3) (hn7 : 7 ≤ n) (c : Fin n) :
    colSum (heffter5Mod3 n) c = 0 := by
  rcases eq_or_ne n 7 with rfl | hne7
  · simp [colSum_heffter5Order7 c]
  · exact colSum_heffter5Mod3_large (by omega) hn4 c

private lemma p0_mem_Icc {n : ℕ} (hn4 : n % 4 = 3) (r : Fin n) :
    1 ≤ p0 n r ∧ p0 n r ≤ (n : ℤ) := by
  have hm_eq := mul_four_add_three_eq hn4
  have hr := r.isLt
  simp only [p0]; split_ifs <;> omega

private lemma p1_mem_Icc {n : ℕ} (hn4 : n % 4 = 3) (r : Fin n) :
    1 ≤ p1 n r ∧ p1 n r ≤ (n : ℤ) := by
  have hm_eq := mul_four_add_three_eq hn4
  have hr := r.isLt
  simp only [p1]; split_ifs <;> omega

private lemma p2_mem_Icc {n : ℕ} (r : Fin n) :
    1 ≤ p2 n r ∧ p2 n r ≤ (n : ℤ) := by
  have hlt : (((r.val + (n - 3) / 4 + 1) % n : ℕ) : ℤ) < (n : ℤ) :=
    Int.ofNat_lt.mpr (Nat.mod_lt _ r.pos)
  simp only [p2]; omega

private lemma p3_mem_Icc {n : ℕ} (r : Fin n) :
    1 ≤ p3 n r ∧ p3 n r ≤ (n : ℤ) := by
  have hlt : (((r.val + 2 * ((n - 3) / 4) + 1) % n : ℕ) : ℤ) < (n : ℤ) :=
    Int.ofNat_lt.mpr (Nat.mod_lt _ r.pos)
  simp only [p3]; omega

private lemma d0_eq_cases {n : ℕ} (hn4 : n % 4 = 3) (r : Fin n) :
    let m := (n - 3) / 4
    (r.val ≤ 2 * m + 1 → d0 n r = -((r.val + m + 1 : ℕ) : ℤ)) ∧
    (2 * m + 2 ≤ r.val → r.val ≤ 3 * m + 1 → d0 n r = ((3 * m + 2 - r.val : ℕ) : ℤ)) ∧
    (3 * m + 2 ≤ r.val → d0 n r = ((7 * m + 5 - r.val : ℕ) : ℤ)) := by
  have hm_eq := mul_four_add_three_eq hn4
  have hr := r.isLt
  have hp01 := p0_add_p1 hn4 r
  simp only [d0, hp01, p2, p3]
  refine ⟨fun h1 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 ↦ ?_⟩
  · have hm1 : (r.val + (n - 3) / 4 + 1) % n = r.val + (n - 3) / 4 + 1 :=
      Nat.mod_eq_of_lt (by omega)
    have hm2 : (r.val + 2 * ((n - 3) / 4) + 1) % n = r.val + 2 * ((n - 3) / 4) + 1 :=
      Nat.mod_eq_of_lt (by omega)
    rw [hm1, hm2]; omega
  · have hm1 : (r.val + (n - 3) / 4 + 1) % n = r.val + (n - 3) / 4 + 1 :=
      Nat.mod_eq_of_lt (by omega)
    have hm2 : (r.val + 2 * ((n - 3) / 4) + 1) % n = r.val + 2 * ((n - 3) / 4) + 1 - n := by
      rw [show r.val + 2 * ((n - 3) / 4) + 1 = n + (r.val + 2 * ((n - 3) / 4) + 1 - n) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hm1, hm2]; omega
  · have hm1 : (r.val + (n - 3) / 4 + 1) % n = r.val + (n - 3) / 4 + 1 - n := by
      rw [show r.val + (n - 3) / 4 + 1 = n + (r.val + (n - 3) / 4 + 1 - n) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
    have hm2 : (r.val + 2 * ((n - 3) / 4) + 1) % n = r.val + 2 * ((n - 3) / 4) + 1 - n := by
      rw [show r.val + 2 * ((n - 3) / 4) + 1 = n + (r.val + 2 * ((n - 3) / 4) + 1 - n) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hm1, hm2]; omega

private lemma d0_natAbs_mem_Icc {n : ℕ} (hn4 : n % 4 = 3) (r : Fin n) :
    1 ≤ (d0 n r).natAbs ∧ (d0 n r).natAbs ≤ n := by
  have hm_eq := mul_four_add_three_eq hn4
  have hr := r.isLt
  obtain ⟨hc1, hc2, hc3⟩ := d0_eq_cases hn4 r
  rcases le_or_gt r.val (2 * ((n - 3) / 4) + 1) with h1 | h1
  · rw [hc1 h1, Int.natAbs_neg, Int.natAbs_natCast]; omega
  · rcases le_or_gt r.val (3 * ((n - 3) / 4) + 1) with h2 | h2
    · rw [hc2 (by omega) h2, Int.natAbs_natCast]; omega
    · rw [hc3 (by omega), Int.natAbs_natCast]; omega

private lemma exists_p0_eq {n : ℕ} (hn4 : n % 4 = 3) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n) :
    ∃ r : Fin n, p0 n r = (k : ℤ) := by
  have hm_eq := mul_four_add_three_eq hn4
  set m := (n - 3) / 4
  rcases le_or_gt k (2 * m + 1) with hk | hk
  · refine ⟨⟨2 * (k - 1) + 1, by omega⟩, ?_⟩
    simp only [p0]
    split_ifs <;> omega
  · refine ⟨⟨2 * (k - (2 * m + 2)), by omega⟩, ?_⟩
    simp only [p0]
    split_ifs <;> omega

private lemma exists_p1_eq {n : ℕ} (hn4 : n % 4 = 3) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n) :
    ∃ r : Fin n, p1 n r = (k : ℤ) := by
  have hm_eq := mul_four_add_three_eq hn4
  set m := (n - 3) / 4
  rcases le_or_gt k (2 * m + 2) with hk | hk
  · refine ⟨⟨2 * (k - 1), by omega⟩, ?_⟩
    simp only [p1]
    split_ifs <;> omega
  · refine ⟨⟨2 * (k - (2 * m + 3)) + 1, by omega⟩, ?_⟩
    simp only [p1]
    split_ifs <;> omega

private lemma exists_p2_eq {n : ℕ} (hn4 : n % 4 = 3) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n) :
    ∃ r : Fin n, p2 n r = (k : ℤ) := by
  have hm_eq := mul_four_add_three_eq hn4
  set m := (n - 3) / 4
  rcases le_or_gt (m + 1) (k - 1) with hk | hk
  · refine ⟨⟨k - 1 - (m + 1), by omega⟩, ?_⟩
    simp only [p2]
    rw [show k - 1 - (m + 1) + m + 1 = k - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    omega
  · refine ⟨⟨n + (k - 1) - (m + 1), by omega⟩, ?_⟩
    simp only [p2]
    rw [show n + (k - 1) - (m + 1) + m + 1 = n + (k - 1) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
    omega

private lemma exists_p3_eq {n : ℕ} (hn4 : n % 4 = 3) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n) :
    ∃ r : Fin n, p3 n r = (k : ℤ) := by
  have hm_eq := mul_four_add_three_eq hn4
  have hv : NeZero n := ⟨by omega⟩
  obtain ⟨r0, hr0⟩ := exists_p2_eq hn4 hk1 hk2
  refine ⟨r0 - ⟨(n - 3) / 4, by omega⟩, ?_⟩
  rw [p3_sub_m hn4, hr0]

private lemma exists_d0_natAbs_eq {n : ℕ} (hn4 : n % 4 = 3) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n) :
    ∃ r : Fin n, (d0 n r).natAbs = k := by
  have hm_eq := mul_four_add_three_eq hn4
  set m := (n - 3) / 4
  rcases le_or_gt k m with hkm | hkm
  · refine ⟨⟨3 * m + 2 - k, by omega⟩, ?_⟩
    rw [(d0_eq_cases hn4 _).2.1 (by dsimp; omega) (by dsimp; omega), Int.natAbs_natCast]
    dsimp; omega
  · rcases le_or_gt k (3 * m + 2) with hkm2 | hkm2
    · refine ⟨⟨k - (m + 1), by omega⟩, ?_⟩
      rw [(d0_eq_cases hn4 _).1 (by dsimp; omega), Int.natAbs_neg, Int.natAbs_natCast]
      dsimp; omega
    · refine ⟨⟨7 * m + 5 - k, by omega⟩, ?_⟩
      rw [(d0_eq_cases hn4 _).2.2 (by dsimp; omega), Int.natAbs_natCast]
      dsimp; omega

private lemma mem_allowedSupport_five_iff {n x : ℕ} :
    x ∈ allowedSupport n 5 5 ↔
      1 ≤ x ∧ x ≤ 5 * n + 2 ∧ x ≠ 2 * n + 1 ∧ x ≠ 4 * n + 2 := by
  rw [mem_allowedSupport, relativeStep_def]
  have hstep : (2 * n * 5 + 5) / 5 = 2 * n + 1 := by omega
  have hhalf : (2 * n * 5 + 5) / 2 = 5 * n + 2 := by omega
  rw [hstep, hhalf]
  constructor
  · rintro ⟨hx1, hx2, hndvd⟩
    refine ⟨hx1, hx2, fun heq ↦ hndvd (heq ▸ dvd_refl _), fun heq ↦ hndvd ?_⟩
    rw [heq]; exact ⟨2, by omega⟩
  · rintro ⟨hx1, hx2, hne1, hne2⟩
    refine ⟨hx1, hx2, fun ⟨q, hq⟩ ↦ ?_⟩
    have hq1 : 1 ≤ q := by
      by_contra hq0
      have : q = 0 := by omega
      subst this; omega
    have hq2 : q ≤ 2 := by
      by_contra hq3
      have : 3 ≤ q := by omega
      have : (2 * n + 1) * 3 ≤ (2 * n + 1) * q := Nat.mul_le_mul_left (2 * n + 1) this
      omega
    rcases (show q = 1 ∨ q = 2 by omega) with rfl | rfl <;> omega

private lemma supportFinset_heffter5Mod3_large {n : ℕ} (hn11 : 11 ≤ n) (hn4 : n % 4 = 3) :
    supportFinset (heffter5Mod3 n) = allowedSupport n 5 5 := by
  have hv : NeZero n := ⟨by omega⟩
  ext x
  rw [mem_supportFinset, mem_allowedSupport_five_iff]
  constructor
  · rintro ⟨r, c, z, hrc, rfl⟩
    rw [heffter5Mod3_eq_diagVal hn11 hn4] at hrc
    simp only [diagVal] at hrc
    split_ifs at hrc
    · obtain rfl := Option.some.inj hrc
      have hd := d0_natAbs_mem_Icc hn4 r
      omega
    · obtain rfl := Option.some.inj hrc
      have hp := p0_mem_Icc hn4 r
      rw [Int.natAbs_neg]; omega
    · obtain rfl := Option.some.inj hrc
      have hp := p1_mem_Icc hn4 r
      rw [Int.natAbs_neg]; omega
    · obtain rfl := Option.some.inj hrc
      have hp := p2_mem_Icc r
      omega
    · obtain rfl := Option.some.inj hrc
      have hp := p3_mem_Icc r
      omega
  · rintro ⟨hx1, hx2, hne1, hne2⟩
    rcases le_or_gt x n with hxn | hxn
    · obtain ⟨r, hr⟩ := exists_d0_natAbs_eq hn4 hx1 hxn
      refine ⟨r, r, d0 n r, ?_, hr⟩
      rw [heffter5Mod3_eq_diagVal hn11 hn4, sub_self, diagVal_zero]
    · rcases le_or_gt x (2 * n) with hx2n | hx2n
      · obtain ⟨r, hr⟩ := exists_p2_eq hn4 (by omega : 1 ≤ x - n) (by omega : x - n ≤ n)
        refine ⟨r, r - ⟨(n - 3) / 4, by omega⟩, (n : ℤ) + p2 n r, ?_, by omega⟩
        rw [heffter5Mod3_eq_diagVal hn11 hn4, sub_sub_cancel_left, diagVal_neg_dm hn11 hn4]
      · rcases le_or_gt x (3 * n + 1) with hx3n | hx3n
        · obtain ⟨r, hr⟩ :=
            exists_p0_eq hn4 (by omega : 1 ≤ x - (2 * n + 1)) (by omega : x - (2 * n + 1) ≤ n)
          refine ⟨r, r - 1, -(2 * (n : ℤ) + 1 + p0 n r), ?_, ?_⟩
          · rw [heffter5Mod3_eq_diagVal hn11 hn4, sub_sub_cancel_left, diagVal_neg_one hn11 hn4]
          · rw [Int.natAbs_neg]; omega
        · rcases le_or_gt x (4 * n + 1) with hx4n | hx4n
          · obtain ⟨r, hr⟩ :=
              exists_p1_eq hn4 (by omega : 1 ≤ x - (3 * n + 1)) (by omega : x - (3 * n + 1) ≤ n)
            refine ⟨r, r + 1, -(3 * (n : ℤ) + 1 + p1 n r), ?_, ?_⟩
            · rw [heffter5Mod3_eq_diagVal hn11 hn4, add_sub_cancel_left, diagVal_one hn11 hn4]
            · rw [Int.natAbs_neg]; omega
          · obtain ⟨r, hr⟩ := exists_p3_eq hn4
              (by omega : 1 ≤ x - (4 * n + 2)) (by omega : x - (4 * n + 2) ≤ n)
            refine ⟨r, r + ⟨(n - 3) / 4, by omega⟩, 4 * (n : ℤ) + 2 + p3 n r, ?_, by omega⟩
            rw [heffter5Mod3_eq_diagVal hn11 hn4, add_sub_cancel_left, diagVal_dm hn11 hn4]

/-- Support finset of `heffter5Mod3 n` equals `allowedSupport n 5 5` for `n % 4 = 3`, `7 ≤ n`. -/
@[simp] theorem supportFinset_heffter5Mod3 {n : ℕ} (hn4 : n % 4 = 3) (hn7 : 7 ≤ n) :
    supportFinset (heffter5Mod3 n) = allowedSupport n 5 5 := by
  rcases eq_or_ne n 7 with rfl | hne7
  · simp [supportFinset_heffter5Order7]
  · exact supportFinset_heffter5Mod3_large (by omega) hn4

/-- For every `n` with `n % 4 = 3` and `7 ≤ n`, `heffter5Mod3 n` is an integer relative Heffter
array `H_5(n; 5)` (in the direct `Option ℤ` formulation `IsIntRelativeHeffterArrayInt`). -/
theorem isIntRelativeHeffterArrayInt_heffter5Mod3 {n : ℕ} (hn4 : n % 4 = 3) (hn7 : 7 ≤ n) :
    IsIntRelativeHeffterArrayInt n 5 5 (heffter5Mod3 n) := by
  have hsupp := supportFinset_heffter5Mod3 hn4 hn7
  refine ⟨by omega, dvd_mul_left 5 (2 * n), rowCount_heffter5Mod3 hn4 hn7,
    colCount_heffter5Mod3 hn4 hn7, ?_, hsupp, rowSum_heffter5Mod3 hn4 hn7,
    colSum_heffter5Mod3 hn4 hn7⟩
  intro i j z hij
  have hm := mem_allowedSupport.mp (hsupp ▸ mem_supportFinset.mpr ⟨i, j, z, hij, rfl⟩)
  exact Int.natAbs_pos.mp hm.1

/-- Reduction of `heffter5Mod3 n` modulo `2 * n * 5 + 5` is an `IsIntRelativeHeffterArray`
for every `n` with `n % 4 = 3` and `7 ≤ n`. -/
theorem isIntRelativeHeffterArray_heffter5Mod3 {n : ℕ} (hn4 : n % 4 = 3) (hn7 : 7 ≤ n) :
    IsIntRelativeHeffterArray n 5 5 (ofIntArray (2 * n * 5 + 5) (heffter5Mod3 n)) :=
  (isIntRelativeHeffterArrayInt_heffter5Mod3 hn4 hn7).toIsIntRelativeHeffterArray

end Mod3

end HeffterArray
