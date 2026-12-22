module

public import PaperLib.Computability.Complexity.ThreeSAT
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Explicit Signed `ℤ`-Matrix for Valiant's `#3SAT` Reduction

Constructs the `(n * (3 + 12 * m) + 15 * m)`-dimensional signed `ℤ`-matrix
`Computability.valiantSignedMat Φ` for any 3-SAT instance `Φ : ThreeSATInstance` with
`n = Φ.numVars` variables and `m = Φ.clauses.length` clauses, characterizes its `+1` entries
(`Computability.valiantSignedPos`) and its `7 * m` static `-1` entries
(`Computability.valiantSignedNeg`, `Computability.valiantNegRow`, `Computability.valiantNegCol`),
and verifies disjointness and index bounds.

## Main declarations

- **Literal indexing**: `Computability.valiantLitVar`, `Computability.valiantLitVar_def`,
  `Computability.valiantLitVar_lt`, `Computability.valiantLitPol`,
  `Computability.valiantLitPol_def`.
- **Signed matrix and entry indicators**: `Computability.valiantSignedDim`,
  `Computability.valiantSignedDim_def`, `Computability.valiantSignedPos`,
  `Computability.valiantSignedPos_def`, `Computability.valiantSignedNeg`,
  `Computability.valiantSignedNeg_def`, `Computability.valiantNegRow`,
  `Computability.valiantNegRow_def`, `Computability.valiantNegCol`,
  `Computability.valiantNegCol_def`, `Computability.valiantNegRow_lt`,
  `Computability.valiantNegCol_lt`, `Computability.valiantNeg_inj`,
  `Computability.valiantSignedNeg_iff`, `Computability.valiantSignedMat_pos_not_neg`,
  `Computability.valiantSignedMat`, `Computability.valiantSignedMat_apply`,
  `Computability.valiantSignedMat_entry_mem`.
-/

public section

namespace Computability

/-! ### Section 1: Literal Indexing and Concrete Signed Matrix Entries -/

/-- Variable index of the `ℓ`-th literal occurrence (`0 ≤ ℓ < 3 * Φ.clauses.length`) in `Φ`
(`0` out of bounds). -/
@[expose]
def valiantLitVar (Φ : ThreeSATInstance) (ℓ : ℕ) : ℕ :=
  let j := ℓ / 3
  let r := ℓ % 3
  if r = 0 then clauseLit1Var Φ j
  else if r = 1 then clauseLit2Var Φ j
  else clauseLit3Var Φ j

/-- Definitional unfolding of `Computability.valiantLitVar`. -/
lemma valiantLitVar_def (Φ : ThreeSATInstance) (ℓ : ℕ) :
    valiantLitVar Φ ℓ =
      (let j := ℓ / 3
      let r := ℓ % 3
      if r = 0 then clauseLit1Var Φ j
      else if r = 1 then clauseLit2Var Φ j
      else clauseLit3Var Φ j) :=
  rfl

/-- Polarity bit of the `ℓ`-th literal occurrence (`0 ≤ ℓ < 3 * Φ.clauses.length`) in `Φ`
(`false` out of bounds). -/
@[expose]
def valiantLitPol (Φ : ThreeSATInstance) (ℓ : ℕ) : Bool :=
  let j := ℓ / 3
  let r := ℓ % 3
  if r = 0 then clauseLit1Pol Φ j
  else if r = 1 then clauseLit2Pol Φ j
  else clauseLit3Pol Φ j

/-- Definitional unfolding of `Computability.valiantLitPol`. -/
lemma valiantLitPol_def (Φ : ThreeSATInstance) (ℓ : ℕ) :
    valiantLitPol Φ ℓ =
      (let j := ℓ / 3
      let r := ℓ % 3
      if r = 0 then clauseLit1Pol Φ j
      else if r = 1 then clauseLit2Pol Φ j
      else clauseLit3Pol Φ j) :=
  rfl

/-- Every in-range literal occurrence `ℓ < 3 * Φ.clauses.length` refers to a valid variable
`< Φ.numVars`. -/
theorem valiantLitVar_lt (Φ : ThreeSATInstance) {ℓ : ℕ} (hℓ : ℓ < 3 * Φ.clauses.length) :
    valiantLitVar Φ ℓ < Φ.numVars := by
  have hj : ℓ / 3 < Φ.clauses.length := Nat.div_lt_of_lt_mul (by omega)
  rw [valiantLitVar_def]
  dsimp only
  split_ifs
  · rw [clauseLit1Var_of_lt hj]; exact (Φ.clauses[ℓ / 3]'hj).1.1.isLt
  · rw [clauseLit2Var_of_lt hj]; exact (Φ.clauses[ℓ / 3]'hj).2.1.1.isLt
  · rw [clauseLit3Var_of_lt hj]; exact (Φ.clauses[ℓ / 3]'hj).2.2.1.isLt

/-- Total dimension `n * (3 + 12 * m) + 15 * m` of Valiant's signed matrix `valiantSignedMat Φ`
for a 3-SAT instance `Φ` with `n = Φ.numVars` and `m = Φ.clauses.length`. -/
@[expose]
def valiantSignedDim (Φ : ThreeSATInstance) : ℕ :=
  Φ.numVars * (3 + 12 * Φ.clauses.length) + 15 * Φ.clauses.length

/-- Definitional unfolding of `Computability.valiantSignedDim`. -/
lemma valiantSignedDim_def (Φ : ThreeSATInstance) :
    valiantSignedDim Φ = Φ.numVars * (3 + 12 * Φ.clauses.length) + 15 * Φ.clauses.length :=
  rfl

/-- Indicator of `+1` entries of `valiantSignedMat Φ` at row `r` and column `c`. -/
@[expose]
def valiantSignedPos (Φ : ThreeSATInstance) (r c : ℕ) : Bool :=
  let n := Φ.numVars
  let m := Φ.clauses.length
  let L := 2 * (3 * m) + 1
  let V := 3 + 12 * m
  let varEnd := n * V
  let clauseEnd := varEnd + 3 * m
  let dim := clauseEnd + 12 * m
  if !(r < dim && c < dim) then false
  else if r < varEnd then
    let vr := r / V
    let or_ := r % V
    if c < varEnd then
      let vc := c / V
      let oc := c % V
      decide (vr = vc) &&
        if or_ = 0 then decide (oc = 1) || decide (oc = 1 + L)
        else
          let b := decide (or_ < 1 + L)
          let i := if or_ < 1 + L then or_ - 1 else or_ - (1 + L)
          decide (oc = or_) ||
            (if i + 1 < L then
              decide (oc = or_ + 1) &&
                !(decide (i % 2 = 0) && decide (valiantLitVar Φ (i / 2) = vr) &&
                  (valiantLitPol Φ (i / 2) != b))
            else decide (oc = 0))
    else if clauseEnd ≤ c then
      let dc := c - clauseEnd
      let ℓc := dc / 4
      let pc := dc % 4
      decide (pc = 2) && decide (vr = valiantLitVar Φ ℓc) &&
        decide (or_ = 1 + (if valiantLitPol Φ ℓc then L else 0) + 2 * ℓc)
    else false
  else if r < clauseEnd then
    let dr := r - varEnd
    if varEnd ≤ c && c < clauseEnd then
      let dc := c - varEnd
      let jr := dr / 3
      let kr := dr % 3
      let jc := dc / 3
      let kc := dc % 3
      decide (jr = jc) &&
        ((decide (kr = 0) && (decide (kc = 0) || decide (kc = 2))) ||
          (decide (kr = 1) && (decide (kc = 0) || decide (kc = 1))) ||
          (decide (kr = 2) && decide (kc = 2)))
    else if clauseEnd ≤ c then
      let dc := c - clauseEnd
      decide (dc % 4 = 0) && decide (dr = dc / 4)
    else false
  else
    let dr := r - clauseEnd
    let ℓr := dr / 4
    let pr := dr % 4
    if c < varEnd then
      let vc := c / V
      let oc := c % V
      decide (pr = 3) && decide (vc = valiantLitVar Φ ℓr) &&
        decide (oc = 1 + (if valiantLitPol Φ ℓr then L else 0) + (2 * ℓr + 1))
    else if c < clauseEnd then
      let dc := c - varEnd
      decide (pr = 1) && decide (dc = ℓr)
    else
      let dc := c - clauseEnd
      let ℓc := dc / 4
      let pc := dc % 4
      decide (ℓr = ℓc) &&
        ((decide (pr = 0) && decide (pc = 0)) ||
          (decide (pr = 2) && decide (pc = 2)) ||
          (decide (pc = 1) && decide (pr ≠ 3)) ||
          (decide (pc = 3) && decide (pr ≠ 0)))

/-- Definitional unfolding of `Computability.valiantSignedPos`. -/
lemma valiantSignedPos_def (Φ : ThreeSATInstance) (r c : ℕ) :
    valiantSignedPos Φ r c =
      (let n := Φ.numVars
      let m := Φ.clauses.length
      let L := 2 * (3 * m) + 1
      let V := 3 + 12 * m
      let varEnd := n * V
      let clauseEnd := varEnd + 3 * m
      let dim := clauseEnd + 12 * m
      if !(r < dim && c < dim) then false
      else if r < varEnd then
        let vr := r / V
        let or_ := r % V
        if c < varEnd then
          let vc := c / V
          let oc := c % V
          decide (vr = vc) &&
            if or_ = 0 then decide (oc = 1) || decide (oc = 1 + L)
            else
              let b := decide (or_ < 1 + L)
              let i := if or_ < 1 + L then or_ - 1 else or_ - (1 + L)
              decide (oc = or_) ||
                (if i + 1 < L then
                  decide (oc = or_ + 1) &&
                    !(decide (i % 2 = 0) && decide (valiantLitVar Φ (i / 2) = vr) &&
                      (valiantLitPol Φ (i / 2) != b))
                else decide (oc = 0))
        else if clauseEnd ≤ c then
          let dc := c - clauseEnd
          let ℓc := dc / 4
          let pc := dc % 4
          decide (pc = 2) && decide (vr = valiantLitVar Φ ℓc) &&
            decide (or_ = 1 + (if valiantLitPol Φ ℓc then L else 0) + 2 * ℓc)
        else false
      else if r < clauseEnd then
        let dr := r - varEnd
        if varEnd ≤ c && c < clauseEnd then
          let dc := c - varEnd
          let jr := dr / 3
          let kr := dr % 3
          let jc := dc / 3
          let kc := dc % 3
          decide (jr = jc) &&
            ((decide (kr = 0) && (decide (kc = 0) || decide (kc = 2))) ||
              (decide (kr = 1) && (decide (kc = 0) || decide (kc = 1))) ||
              (decide (kr = 2) && decide (kc = 2)))
        else if clauseEnd ≤ c then
          let dc := c - clauseEnd
          decide (dc % 4 = 0) && decide (dr = dc / 4)
        else false
      else
        let dr := r - clauseEnd
        let ℓr := dr / 4
        let pr := dr % 4
        if c < varEnd then
          let vc := c / V
          let oc := c % V
          decide (pr = 3) && decide (vc = valiantLitVar Φ ℓr) &&
            decide (oc = 1 + (if valiantLitPol Φ ℓr then L else 0) + (2 * ℓr + 1))
        else if c < clauseEnd then
          let dc := c - varEnd
          decide (pr = 1) && decide (dc = ℓr)
        else
          let dc := c - clauseEnd
          let ℓc := dc / 4
          let pc := dc % 4
          decide (ℓr = ℓc) &&
            ((decide (pr = 0) && decide (pc = 0)) ||
              (decide (pr = 2) && decide (pc = 2)) ||
              (decide (pc = 1) && decide (pr ≠ 3)) ||
              (decide (pc = 3) && decide (pr ≠ 0)))) :=
  rfl

/-- Indicator of `-1` entries of `valiantSignedMat` for `(n, m)` at row `r` and column `c`. -/
@[expose]
def valiantSignedNeg (n m r c : ℕ) : Bool :=
  let varEnd := n * (3 + 12 * m)
  let clauseEnd := varEnd + 3 * m
  let dim := clauseEnd + 12 * m
  if !(r < dim && c < dim) then false
  else if varEnd ≤ r && r < clauseEnd && varEnd ≤ c && c < clauseEnd then
    let dr := r - varEnd
    let dc := c - varEnd
    decide (dr / 3 = dc / 3) && decide (dr % 3 = 2) && decide (dc % 3 = 1)
  else if clauseEnd ≤ r && clauseEnd ≤ c then
    let dr := r - clauseEnd
    let dc := c - clauseEnd
    decide (dr / 4 = dc / 4) &&
      ((decide (dr % 4 = 0) && decide (dc % 4 = 3)) ||
        (decide (dr % 4 = 3) && decide (dc % 4 = 1)))
  else false

/-- Definitional unfolding of `Computability.valiantSignedNeg`. -/
lemma valiantSignedNeg_def (n m r c : ℕ) :
    valiantSignedNeg n m r c =
      (let varEnd := n * (3 + 12 * m)
      let clauseEnd := varEnd + 3 * m
      let dim := clauseEnd + 12 * m
      if !(r < dim && c < dim) then false
      else if varEnd ≤ r && r < clauseEnd && varEnd ≤ c && c < clauseEnd then
        let dr := r - varEnd
        let dc := c - varEnd
        decide (dr / 3 = dc / 3) && decide (dr % 3 = 2) && decide (dc % 3 = 1)
      else if clauseEnd ≤ r && clauseEnd ≤ c then
        let dr := r - clauseEnd
        let dc := c - clauseEnd
        decide (dr / 4 = dc / 4) &&
          ((decide (dr % 4 = 0) && decide (dc % 4 = 3)) ||
            (decide (dr % 4 = 3) && decide (dc % 4 = 1)))
      else false) :=
  rfl

/-- Row index of the `k`-th negative (`-1`) entry (`0 ≤ k < 7 * m`). -/
@[expose]
def valiantNegRow (n m k : ℕ) : ℕ :=
  let varEnd := n * (3 + 12 * m)
  let clauseEnd := varEnd + 3 * m
  if k < m then varEnd + 3 * k + 2
  else if k < 4 * m then clauseEnd + 4 * (k - m)
  else clauseEnd + 4 * (k - 4 * m) + 3

/-- Definitional unfolding of `Computability.valiantNegRow`. -/
lemma valiantNegRow_def (n m k : ℕ) :
    valiantNegRow n m k =
      (let varEnd := n * (3 + 12 * m)
      let clauseEnd := varEnd + 3 * m
      if k < m then varEnd + 3 * k + 2
      else if k < 4 * m then clauseEnd + 4 * (k - m)
      else clauseEnd + 4 * (k - 4 * m) + 3) :=
  rfl

/-- Column index of the `k`-th negative (`-1`) entry (`0 ≤ k < 7 * m`). -/
@[expose]
def valiantNegCol (n m k : ℕ) : ℕ :=
  let varEnd := n * (3 + 12 * m)
  let clauseEnd := varEnd + 3 * m
  if k < m then varEnd + 3 * k + 1
  else if k < 4 * m then clauseEnd + 4 * (k - m) + 3
  else clauseEnd + 4 * (k - 4 * m) + 1

/-- Definitional unfolding of `Computability.valiantNegCol`. -/
lemma valiantNegCol_def (n m k : ℕ) :
    valiantNegCol n m k =
      (let varEnd := n * (3 + 12 * m)
      let clauseEnd := varEnd + 3 * m
      if k < m then varEnd + 3 * k + 1
      else if k < 4 * m then clauseEnd + 4 * (k - m) + 3
      else clauseEnd + 4 * (k - 4 * m) + 1) :=
  rfl

/-- Every in-range negative row index `k < 7 * m` lies strictly below
`n * (3 + 12 * m) + 15 * m`. -/
theorem valiantNegRow_lt {n m k : ℕ} (hk : k < 7 * m) :
    valiantNegRow n m k < n * (3 + 12 * m) + 15 * m := by
  rw [valiantNegRow_def]
  dsimp only
  split_ifs <;> omega

/-- Every in-range negative column index `k < 7 * m` lies strictly below
`n * (3 + 12 * m) + 15 * m`. -/
theorem valiantNegCol_lt {n m k : ℕ} (hk : k < 7 * m) :
    valiantNegCol n m k < n * (3 + 12 * m) + 15 * m := by
  rw [valiantNegCol_def]
  dsimp only
  split_ifs <;> omega

/-- The negative row indices `valiantNegRow n m k` are pairwise distinct for `k : ℕ`. -/
theorem valiantNeg_inj {n m k₁ k₂ : ℕ}
    (hrow : valiantNegRow n m k₁ = valiantNegRow n m k₂) : k₁ = k₂ := by
  rw [valiantNegRow_def, valiantNegRow_def] at hrow
  dsimp only at hrow
  split_ifs at hrow <;> omega

/-- Exact characterization of negative entries via the `7 * m` positions
`(valiantNegRow, valiantNegCol)`. -/
theorem valiantSignedNeg_iff (n m r c : ℕ) :
    valiantSignedNeg n m r c = true ↔
      ∃ k : Fin (7 * m), r = valiantNegRow n m k.val ∧ c = valiantNegCol n m k.val := by
  let varEnd := n * (3 + 12 * m)
  let clauseEnd := varEnd + 3 * m
  let dim := clauseEnd + 12 * m
  constructor
  · intro h
    rw [valiantSignedNeg_def] at h
    dsimp only at h
    split_ifs at h with hdim hcl hxor
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcl h
      have hdim' : r < dim ∧ c < dim := by
        by_contra hc
        apply hdim
        simp only [not_and_or, not_lt, dim, clauseEnd, varEnd] at hc
        rcases hc with hle | hle <;> simp [Nat.not_lt.mpr hle]
      rcases h with ⟨⟨hdiv, hr3⟩, hc3⟩
      have hsub : r - varEnd < 3 * m := by omega
      have hk : (r - varEnd) / 3 < 7 * m := by
        have : (r - varEnd) / 3 < m := Nat.div_lt_of_lt_mul (by omega)
        omega
      refine ⟨⟨(r - varEnd) / 3, hk⟩, ?_, ?_⟩
      · have hlt : (r - varEnd) / 3 < m := Nat.div_lt_of_lt_mul (by omega)
        rw [valiantNegRow_def]
        dsimp only
        rw [ite_eq_left hlt]
        have hdm := Nat.div_add_mod (r - varEnd) 3
        omega
      · have hlt : (r - varEnd) / 3 < m := Nat.div_lt_of_lt_mul (by omega)
        rw [valiantNegCol_def]
        dsimp only
        rw [ite_eq_left hlt, hdiv]
        have hdm := Nat.div_add_mod (c - varEnd) 3
        omega
    · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hxor h
      have hdim' : r < dim ∧ c < dim := by
        by_contra hc
        apply hdim
        simp only [not_and_or, not_lt, dim, clauseEnd, varEnd] at hc
        rcases hc with hle | hle <;> simp [Nat.not_lt.mpr hle]
      have hsub : r - clauseEnd < 12 * m := by omega
      have hlt : (r - clauseEnd) / 4 < 3 * m := Nat.div_lt_of_lt_mul (by omega)
      rcases h with ⟨hdiv, ⟨hr0, hc3⟩ | ⟨hr3, hc1⟩⟩
      · refine ⟨⟨m + (r - clauseEnd) / 4, by omega⟩, ?_, ?_⟩
        · rw [valiantNegRow_def]
          dsimp only
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          have hdm := Nat.div_add_mod (r - clauseEnd) 4
          omega
        · rw [valiantNegCol_def]
          dsimp only
          rw [ite_eq_right (by omega), ite_eq_left (by omega), hdiv]
          have hdm := Nat.div_add_mod (c - clauseEnd) 4
          omega
      · refine ⟨⟨4 * m + (r - clauseEnd) / 4, by omega⟩, ?_, ?_⟩
        · rw [valiantNegRow_def]
          dsimp only
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          have hdm := Nat.div_add_mod (r - clauseEnd) 4
          omega
        · rw [valiantNegCol_def]
          dsimp only
          rw [ite_eq_right (by omega), ite_eq_right (by omega), hdiv]
          have hdm := Nat.div_add_mod (c - clauseEnd) 4
          omega
  · rintro ⟨⟨k, hk⟩, rfl, rfl⟩
    rw [valiantSignedNeg_def, valiantNegRow_def, valiantNegCol_def]
    dsimp only
    by_cases h1 : k < m
    · simp only [h1, ↓reduceIte]
      rw [ite_eq_right (by simp only [Bool.not_eq_true', Bool.and_eq_false_iff,
          decide_eq_false_iff_not, not_lt]; omega),
        ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
      have hdr : n * (3 + 12 * m) + 3 * k + 2 - n * (3 + 12 * m) = 3 * k + 2 := by omega
      have hdc : n * (3 + 12 * m) + 3 * k + 1 - n * (3 + 12 * m) = 3 * k + 1 := by omega
      rw [hdr, hdc]
      simp [Nat.mul_add_div]
    · by_cases h2 : k < 4 * m
      · simp only [h1, h2, ↓reduceIte]
        rw [ite_eq_right (by simp only [Bool.not_eq_true', Bool.and_eq_false_iff,
            decide_eq_false_iff_not, not_lt]; omega),
          ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
          ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
        have hdr : n * (3 + 12 * m) + 3 * m + 4 * (k - m) -
            (n * (3 + 12 * m) + 3 * m) = 4 * (k - m) := by omega
        have hdc : n * (3 + 12 * m) + 3 * m + 4 * (k - m) + 3 -
            (n * (3 + 12 * m) + 3 * m) = 4 * (k - m) + 3 := by omega
        rw [hdr, hdc]
        simp [Nat.mul_add_div]
      · simp only [h1, h2, ↓reduceIte]
        rw [ite_eq_right (by simp only [Bool.not_eq_true', Bool.and_eq_false_iff,
            decide_eq_false_iff_not, not_lt]; omega),
          ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
          ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
        have hdr : n * (3 + 12 * m) + 3 * m + 4 * (k - 4 * m) + 3 -
            (n * (3 + 12 * m) + 3 * m) = 4 * (k - 4 * m) + 3 := by omega
        have hdc : n * (3 + 12 * m) + 3 * m + 4 * (k - 4 * m) + 1 -
            (n * (3 + 12 * m) + 3 * m) = 4 * (k - 4 * m) + 1 := by omega
        rw [hdr, hdc]
        simp [Nat.mul_add_div]

/-- Positive and negative entry indicators are mutually exclusive. -/
theorem valiantSignedMat_pos_not_neg (Φ : ThreeSATInstance) (r c : ℕ) :
    ¬ (valiantSignedPos Φ r c = true ∧
      valiantSignedNeg Φ.numVars Φ.clauses.length r c = true) := by
  rintro ⟨hp, hn⟩
  rw [valiantSignedPos_def] at hp
  rw [valiantSignedNeg_def] at hn
  dsimp only at hp hn
  split_ifs at hn with hdim hcl hxor
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hdim hcl hn
    rw [ite_eq_right (by simp [hdim]), ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_left (by simp [hcl])] at hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hp
    rcases hp.2 with (⟨h0, _⟩ | ⟨h1, _⟩) | ⟨h2, h2c⟩ <;> omega
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hdim hxor hn
    rw [ite_eq_right (by simp [hdim]), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)] at hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hp
    rcases hn.2 with ⟨hr0, hc3⟩ | ⟨hr3, hc1⟩
    · rcases hp.2 with ((⟨_, h0⟩ | ⟨h2, _⟩) | ⟨h1, _⟩) | ⟨_, hne⟩ <;> omega
    · rcases hp.2 with ((⟨h0, _⟩ | ⟨h2, _⟩) | ⟨_, hne⟩) | ⟨h3, _⟩ <;> omega

/-- Valiant's explicit signed matrix over `ℤ` for a 3-SAT instance `Φ`. -/
@[expose]
def valiantSignedMat (Φ : ThreeSATInstance) :
    Matrix (Fin (valiantSignedDim Φ)) (Fin (valiantSignedDim Φ)) ℤ :=
  Matrix.of fun r c ↦
    if valiantSignedPos Φ r.val c.val then 1
    else if valiantSignedNeg Φ.numVars Φ.clauses.length r.val c.val then -1
    else 0

/-- Explicit entry formula for `valiantSignedMat Φ`. -/
@[simp]
theorem valiantSignedMat_apply (Φ : ThreeSATInstance) (r c : Fin (valiantSignedDim Φ)) :
    valiantSignedMat Φ r c =
      if valiantSignedPos Φ r.val c.val then 1
      else if valiantSignedNeg Φ.numVars Φ.clauses.length r.val c.val then -1
      else 0 :=
  rfl

/-- Every entry of `valiantSignedMat Φ` belongs to `{-1, 0, 1}`. -/
theorem valiantSignedMat_entry_mem (Φ : ThreeSATInstance) (r c : Fin (valiantSignedDim Φ)) :
    valiantSignedMat Φ r c = 1 ∨ valiantSignedMat Φ r c = 0 ∨ valiantSignedMat Φ r c = -1 := by
  rw [valiantSignedMat_apply]
  split_ifs <;> simp

end Computability
