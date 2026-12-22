module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Ring

/-!
# Radix-$p$ Digit Representations and Single-Digit Perturbations

This module develops little-endian radix-$p$ digit vectors
`PaperLib.InformationTheory.GolayComplementary.pAryDigits` in `Fin m → ZMod p`, integer evaluation
`PaperLib.InformationTheory.GolayComplementary.ofPAryDigits`, the radix-$p$ bijection between
`{0, …, p ^ m - 1}` and `Fin m → ZMod p`, single-coordinate update identities, and
most-significant-digit prefix bounds used in extended Boolean function constructions of Golay
complementary sets.

## Main definitions

* `PaperLib.InformationTheory.GolayComplementary.pAryDigits`: little-endian radix-`p` digit vector
  `Fin m → ZMod p` of `i : ℕ`, with `α`-th coordinate `((i / p ^ α.1 : ℕ) : ZMod p)`.
* `PaperLib.InformationTheory.GolayComplementary.ofPAryDigits`: integer evaluation
  `∑ α : Fin m, (x α).val * p ^ α.1` of a digit vector `x : Fin m → ZMod p`.

## Main results

* `PaperLib.InformationTheory.GolayComplementary.pAryDigits_ofPAryDigits`,
  `PaperLib.InformationTheory.GolayComplementary.ofPAryDigits_pAryDigits`,
  `PaperLib.InformationTheory.GolayComplementary.ofPAryDigits_lt_pow`,
  `PaperLib.InformationTheory.GolayComplementary.ofPAryDigits_injective`,
  `PaperLib.InformationTheory.GolayComplementary.pAryDigits_injOn`, and
  `PaperLib.InformationTheory.GolayComplementary.pAryDigits_eq_iff`: radix-`p` bijection between
  `{0, …, p ^ m - 1}` and `Fin m → ZMod p`.
* `PaperLib.InformationTheory.GolayComplementary.ofPAryDigits_update`,
  `PaperLib.InformationTheory.GolayComplementary.ofPAryDigits_lt_of_last_lt`,
  `PaperLib.InformationTheory.GolayComplementary.ofPAryDigits_lt_of_last_lt_pred`,
  `PaperLib.InformationTheory.GolayComplementary.ofPAryDigits_lt_of_last_eq_zero`,
  `PaperLib.InformationTheory.GolayComplementary.eq_pow_and_digits_eq_sub_one_of_last_eq_zero`,
  and `PaperLib.InformationTheory.GolayComplementary.last_digit_lt_of_digits_eq_below`:
  single-coordinate update identity and prefix/last-digit bounds for truncated radix-`p` index sets
  `{0, …, L - 1}`.

## References

* Richard P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press, 1997,
  DOI: `10.1017/CBO9780511805967`.
* Florence J. MacWilliams and Neil J. A. Sloane, *The Theory of Error-Correcting Codes*,
  North-Holland, 1977, ISBN `0-444-85193-3`, DOI: `10.1016/S0924-6509(08)X7030-8`.
* Abhishek Roy, Sudhan Majhi, Subhabrata Paul, *Systematic Construction of Golay Complementary
  Sets of Arbitrary Lengths and Alphabet Sizes*, arXiv:2405.01421 (2024) (source licensed under
  CC BY 4.0).
-/

public section

namespace PaperLib.InformationTheory.GolayComplementary

/-! ### Little-Endian Radix-`p` Digit Vectors -/

section PAryDigits

/-- Little-endian radix-`p` digit vector `(i_0, \dots, i_{m-1}) : Fin m → ZMod p` of `i : ℕ`,
with `α`-th coordinate `((i / p ^ α.1 : ℕ) : ZMod p)`. -/
@[expose]
def pAryDigits (p m i : ℕ) : Fin m → ZMod p :=
  fun α ↦ ((i / p ^ α.val : ℕ) : ZMod p)

/-- Definitional equation for `PaperLib.InformationTheory.GolayComplementary.pAryDigits`. -/
theorem pAryDigits_def (p m i : ℕ) :
    pAryDigits p m i = fun α : Fin m ↦ ((i / p ^ α.val : ℕ) : ZMod p) :=
  rfl

/-- Pointwise evaluation formula for
`PaperLib.InformationTheory.GolayComplementary.pAryDigits`. -/
@[simp, grind =]
theorem pAryDigits_apply (p m i : ℕ) (α : Fin m) :
    pAryDigits p m i α = ((i / p ^ α.val : ℕ) : ZMod p) :=
  rfl

/-- The radix-`p` digit vector of `0` vanishes identically. -/
@[simp]
theorem pAryDigits_zero (p m : ℕ) : pAryDigits p m 0 = 0 := by
  ext α
  simp

/-- Canonical natural-number representative of the `α`-th radix-`p` digit of `i`. -/
theorem val_pAryDigits (p m i : ℕ) (α : Fin m) :
    (pAryDigits p m i α).val = i / p ^ α.val % p := by
  simp [ZMod.val_natCast]

/-- Least-significant coordinate `0 : Fin (m + 1)` of `pAryDigits p (m + 1) i`. -/
theorem pAryDigits_succ_zero (p m i : ℕ) :
    pAryDigits p (m + 1) i 0 = (i : ZMod p) := by
  simp

/-- Coordinate shift `α.succ` in `pAryDigits p (m + 1) i` corresponds to integer division of `i`
by `p`. -/
theorem pAryDigits_succ_succ (p m i : ℕ) (α : Fin m) :
    pAryDigits p (m + 1) i α.succ = pAryDigits p m (i / p) α := by
  simp [pow_succ', Nat.div_div_eq_div_mul]

/-- Most-significant coordinate `Fin.last m` of `pAryDigits p (m + 1) i`. -/
theorem pAryDigits_last_eq_div (p m i : ℕ) :
    pAryDigits p (m + 1) i (Fin.last m) = ((i / p ^ m : ℕ) : ZMod p) := by
  simp

/-- For `0 < p`, every radix-`p` digit of `p ^ m - 1` has canonical representative `p - 1`. -/
theorem pAryDigits_pow_pred {p m : ℕ} (hp : 0 < p) :
    pAryDigits p m (p ^ m - 1) = fun _ ↦ ((p - 1 : ℕ) : ZMod p) := by
  induction m with
  | zero =>
    ext α
    exact Fin.elim0 α
  | succ m ih =>
    have hpow_pos : 0 < p ^ m := pow_pos hp m
    have hpred : p ^ (m + 1) - 1 = p * (p ^ m - 1) + (p - 1) := by
      calc p ^ (m + 1) - 1
          = p * ((p ^ m - 1) + 1) - 1 := by rw [Nat.sub_add_cancel hpow_pos, pow_succ']
        _ = p * (p ^ m - 1) + (p - 1) := by
          rw [mul_add, mul_one, Nat.add_sub_assoc hp]
    ext α
    refine Fin.cases ?_ ?_ α
    · rw [pAryDigits_succ_zero, hpred]
      push_cast
      rw [ZMod.natCast_self, zero_mul, zero_add]
    · intro β
      rw [pAryDigits_succ_succ, hpred,
        Nat.mul_add_div hp (p ^ m - 1) (p - 1),
        Nat.div_eq_of_lt (Nat.sub_lt hp Nat.zero_lt_one), add_zero]
      exact congrFun ih β

end PAryDigits

/-! ### Integer Evaluation and Radix-`p` Bijection -/

section OfPAryDigits

/-- Integer value `∑ α : Fin m, (x α).val * p ^ α.1` of a radix-`p` digit vector
`x : Fin m → ZMod p`. -/
@[expose]
def ofPAryDigits (p : ℕ) {m : ℕ} (x : Fin m → ZMod p) : ℕ :=
  ∑ α : Fin m, (x α).val * p ^ α.val

/-- Definitional equation for `PaperLib.InformationTheory.GolayComplementary.ofPAryDigits`. -/
theorem ofPAryDigits_def (p : ℕ) {m : ℕ} (x : Fin m → ZMod p) :
    ofPAryDigits p x = ∑ α : Fin m, (x α).val * p ^ α.val :=
  rfl

/-- Pointwise evaluation formula for
`PaperLib.InformationTheory.GolayComplementary.ofPAryDigits`. -/
@[simp, grind =]
theorem ofPAryDigits_apply (p : ℕ) {m : ℕ} (x : Fin m → ZMod p) :
    ofPAryDigits p x = ∑ α : Fin m, (x α).val * p ^ α.val :=
  rfl

/-- The all-zero digit vector evaluates to `0`. -/
theorem ofPAryDigits_zero (p : ℕ) {m : ℕ} :
    ofPAryDigits p (0 : Fin m → ZMod p) = 0 := by
  simp

/-- Least-significant digit splitting of `ofPAryDigits p x` on `Fin (m + 1)`. -/
theorem ofPAryDigits_succ_eq_add (p : ℕ) {m : ℕ} (x : Fin (m + 1) → ZMod p) :
    ofPAryDigits p x = (x 0).val + p * ofPAryDigits p (fun α : Fin m ↦ x α.succ) := by
  rw [ofPAryDigits_apply, Fin.sum_univ_succ, ofPAryDigits_apply, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  ring

/-- Most-significant digit splitting of `ofPAryDigits p x` on `Fin (m + 1)`. -/
theorem ofPAryDigits_snoc_eq_add (p : ℕ) {m : ℕ} (x : Fin (m + 1) → ZMod p) :
    ofPAryDigits p x =
      ofPAryDigits p (fun α : Fin m ↦ x α.castSucc) + (x (Fin.last m)).val * p ^ m := by
  rw [ofPAryDigits_apply, Fin.sum_univ_castSucc, ofPAryDigits_apply]
  simp only [Fin.val_castSucc, Fin.val_last]

variable {p m : ℕ}

/-- Every `m`-tuple of radix-`p` digits evaluates to a natural number strictly below `p ^ m`. -/
theorem ofPAryDigits_lt_pow (hp : 0 < p) (x : Fin m → ZMod p) :
    ofPAryDigits p x < p ^ m := by
  have : NeZero p := ⟨hp.ne'⟩
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [ofPAryDigits_snoc_eq_add]
    have hinit : ofPAryDigits p (fun α : Fin m ↦ x α.castSucc) < p ^ m :=
      ih (fun α : Fin m ↦ x α.castSucc)
    have hlast : (x (Fin.last m)).val ≤ p - 1 :=
      Nat.le_pred_of_lt (ZMod.val_lt (x (Fin.last m)))
    calc ofPAryDigits p (fun α : Fin m ↦ x α.castSucc) + (x (Fin.last m)).val * p ^ m
        < p ^ m + (x (Fin.last m)).val * p ^ m := Nat.add_lt_add_right hinit _
      _ ≤ p ^ m + (p - 1) * p ^ m :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hlast) _
      _ = p ^ (m + 1) := by
        rw [← one_add_mul, show 1 + (p - 1) = p by omega, pow_succ']

/-- Extracting `m` radix-`p` digits from `ofPAryDigits p x` recovers `x` whenever `0 < p`. -/
theorem pAryDigits_ofPAryDigits (hp : 0 < p) (x : Fin m → ZMod p) :
    pAryDigits p m (ofPAryDigits p x) = x := by
  have : NeZero p := ⟨hp.ne'⟩
  induction m with
  | zero =>
    ext α
    exact Fin.elim0 α
  | succ m ih =>
    ext α
    refine Fin.cases ?_ ?_ α
    · rw [pAryDigits_succ_zero, ofPAryDigits_succ_eq_add]
      push_cast
      rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    · intro β
      rw [pAryDigits_succ_succ, ofPAryDigits_succ_eq_add,
        Nat.add_mul_div_left (x 0).val _ hp,
        Nat.div_eq_of_lt (ZMod.val_lt (x 0)), zero_add]
      exact congrFun (ih (fun γ : Fin m ↦ x γ.succ)) β

/-- Evaluating the `m` radix-`p` digits of `i < p ^ m` recovers `i`. -/
theorem ofPAryDigits_pAryDigits (hp : 0 < p) {i : ℕ} (hi : i < p ^ m) :
    ofPAryDigits p (pAryDigits p m i) = i := by
  induction m generalizing i with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hi
    subst hi
    simp
  | succ m ih =>
    rw [ofPAryDigits_succ_eq_add, pAryDigits_succ_zero, ZMod.val_natCast]
    have hdiv_lt : i / p < p ^ m := by
      rw [pow_succ', mul_comm] at hi
      exact (Nat.div_lt_iff_lt_mul hp).mpr hi
    have htail : (fun α : Fin m ↦ pAryDigits p (m + 1) i α.succ) = pAryDigits p m (i / p) := by
      ext α
      exact pAryDigits_succ_succ p m i α
    rw [htail, ih hdiv_lt, Nat.mod_add_div]

/-- `ofPAryDigits p` is injective on `Fin m → ZMod p` whenever `0 < p`. -/
theorem ofPAryDigits_injective (hp : 0 < p) :
    Function.Injective (ofPAryDigits p : (Fin m → ZMod p) → ℕ) := by
  intro x y hxy
  rw [← pAryDigits_ofPAryDigits hp x, ← pAryDigits_ofPAryDigits hp y, hxy]

/-- `pAryDigits p m` is injective on `Set.Iio (p ^ m)` whenever `0 < p`. -/
theorem pAryDigits_injOn (hp : 0 < p) :
    Set.InjOn (pAryDigits p m) (Set.Iio (p ^ m)) := by
  intro i hi j hj hij
  rw [← ofPAryDigits_pAryDigits hp hi, ← ofPAryDigits_pAryDigits hp hj, hij]

/-- Equality of `m`-digit radix-`p` expansions on `{0, …, p ^ m - 1}` is equivalent to equality
of the underlying natural numbers. -/
theorem pAryDigits_eq_iff (hp : 0 < p) {i j : ℕ} (hi : i < p ^ m) (hj : j < p ^ m) :
    pAryDigits p m i = pAryDigits p m j ↔ i = j :=
  (pAryDigits_injOn hp).eq_iff hi hj

end OfPAryDigits

/-! ### Single-Coordinate Perturbations and Prefix Bounds -/

section PerturbationsAndBounds

variable {p m : ℕ}

private lemma ofPAryDigits_lt_pow_of_eq_zero (hp : 0 < p) {k : ℕ} {y : Fin m → ZMod p}
    (hy : ∀ α : Fin m, k ≤ α.val → y α = 0) :
    ofPAryDigits p y < p ^ k := by
  induction m generalizing k with
  | zero =>
    simp only [ofPAryDigits_apply, Finset.univ_eq_empty, Finset.sum_empty]
    exact pow_pos hp k
  | succ m ih =>
    rcases le_or_gt k m with hkm | hmk
    · rw [ofPAryDigits_snoc_eq_add]
      have hlast : y (Fin.last m) = 0 := hy (Fin.last m) (by simpa using hkm)
      rw [hlast, ZMod.val_zero, zero_mul, add_zero]
      exact ih (fun α hα ↦ hy α.castSucc (by simpa using hα))
    · exact lt_of_lt_of_le (ofPAryDigits_lt_pow hp y) (Nat.pow_le_pow_right hp hmk)

private lemma eq_zero_of_ofPAryDigits_lt_pow (hp : 0 < p) {k : ℕ} {z : Fin m → ZMod p}
    (hz : ofPAryDigits p z < p ^ k) (α : Fin m) (hα : k ≤ α.val) :
    z α = 0 := by
  have : NeZero p := ⟨hp.ne'⟩
  by_contra hne
  have hval_pos : 0 < (z α).val := by
    by_contra hzero
    have hval0 : (z α).val = 0 := Nat.eq_zero_of_not_pos hzero
    apply hne
    rw [← ZMod.natCast_zmod_val (z α), hval0, Nat.cast_zero]
  have hterm : p ^ k ≤ (z α).val * p ^ α.val := by
    calc p ^ k
        = 1 * p ^ k := (one_mul _).symm
      _ ≤ (z α).val * p ^ α.val :=
        Nat.mul_le_mul hval_pos (Nat.pow_le_pow_right hp hα)
  have hsum : (z α).val * p ^ α.val ≤ ofPAryDigits p z := by
    rw [ofPAryDigits_apply]
    exact Finset.single_le_sum (f := fun β : Fin m ↦ (z β).val * p ^ β.val)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ α)
  exact absurd (lt_of_le_of_lt (le_trans hterm hsum) hz) (lt_irrefl _)

/-- Updating coordinate `r : Fin m` of `x` to `d` shifts `ofPAryDigits p x` by
`d.val * p ^ r.1 - (x r).val * p ^ r.1`. -/
theorem ofPAryDigits_update (hp : 0 < p) (x : Fin m → ZMod p) (r : Fin m) (d : ZMod p) :
    ofPAryDigits p (Function.update x r d) + (x r).val * p ^ r.val =
      ofPAryDigits p x + d.val * p ^ r.val := by
  have : NeZero p := ⟨hp.ne'⟩
  have hmod : (x r).val % p = (x r).val := Nat.mod_eq_of_lt (ZMod.val_lt (x r))
  rw [ofPAryDigits_apply, ofPAryDigits_apply]
  have hsplit₁ :
      (∑ α : Fin m, (Function.update x r d α).val * p ^ α.val) =
        d.val * p ^ r.val + ∑ α ∈ Finset.univ.erase r, (x α).val * p ^ α.val := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hα)]
  have hsplit₂ :
      (∑ α : Fin m, (x α).val * p ^ α.val) =
        (x r).val * p ^ r.val + ∑ α ∈ Finset.univ.erase r, (x α).val * p ^ α.val :=
    (Finset.add_sum_erase Finset.univ (fun α : Fin m ↦ (x α).val * p ^ α.val)
      (Finset.mem_univ r)).symm
  rw [hsplit₁, hsplit₂, ← hmod]
  ring

/-- Strictly smaller most-significant digit implies strictly smaller `ofPAryDigits` value. -/
theorem ofPAryDigits_lt_of_last_lt (hp : 0 < p) {x y : Fin (m + 1) → ZMod p}
    (hxy : (x (Fin.last m)).val < (y (Fin.last m)).val) :
    ofPAryDigits p x < ofPAryDigits p y := by
  calc ofPAryDigits p x
      = ofPAryDigits p (fun α : Fin m ↦ x α.castSucc) + (x (Fin.last m)).val * p ^ m :=
        ofPAryDigits_snoc_eq_add p x
    _ < p ^ m + (x (Fin.last m)).val * p ^ m :=
      Nat.add_lt_add_right (ofPAryDigits_lt_pow hp (fun α : Fin m ↦ x α.castSucc)) _
    _ = ((x (Fin.last m)).val + 1) * p ^ m := by ring
    _ ≤ (y (Fin.last m)).val * p ^ m := Nat.mul_le_mul_right _ hxy
    _ ≤ ofPAryDigits p (fun α : Fin m ↦ y α.castSucc) + (y (Fin.last m)).val * p ^ m :=
      Nat.le_add_left _ _
    _ = ofPAryDigits p y := (ofPAryDigits_snoc_eq_add p y).symm

/-- If `L - 1 = ofPAryDigits p d`, any digit vector `x` whose most-significant digit has
representative strictly below `(d (Fin.last m)).val` evaluates strictly below `L`. -/
theorem ofPAryDigits_lt_of_last_lt_pred (hp : 0 < p) {L : ℕ} {d x : Fin (m + 1) → ZMod p}
    (hL : L - 1 = ofPAryDigits p d)
    (hxd : (x (Fin.last m)).val < (d (Fin.last m)).val) :
    ofPAryDigits p x < L := by
  have hlt : ofPAryDigits p x < ofPAryDigits p d := ofPAryDigits_lt_of_last_lt hp hxd
  rw [← hL] at hlt
  exact lt_of_lt_of_le hlt (Nat.sub_le L 1)

/-- If `p ^ m ≤ L` and `x (Fin.last m) = 0`, then `ofPAryDigits p x < L`. -/
theorem ofPAryDigits_lt_of_last_eq_zero (hp : 0 < p) {L : ℕ} {x : Fin (m + 1) → ZMod p}
    (hL : p ^ m ≤ L) (hx : x (Fin.last m) = 0) :
    ofPAryDigits p x < L := by
  have hlt : ofPAryDigits p x < p ^ m := by
    rw [ofPAryDigits_snoc_eq_add, hx, ZMod.val_zero, zero_mul, add_zero]
    exact ofPAryDigits_lt_pow hp (fun α : Fin m ↦ x α.castSucc)
  exact lt_of_lt_of_le hlt hL

/-- If `p ^ m ≤ L`, `L - 1 = ofPAryDigits p d`, and `d (Fin.last m) = 0`, then
`L = p ^ m` and every lower coordinate `d α.castSucc` has canonical representative `p - 1`. -/
theorem eq_pow_and_digits_eq_sub_one_of_last_eq_zero (hp : 0 < p) {L : ℕ}
    {d : Fin (m + 1) → ZMod p} (hpmL : p ^ m ≤ L)
    (hLd : L - 1 = ofPAryDigits p d) (hd : d (Fin.last m) = 0) :
    L = p ^ m ∧ ∀ α : Fin m, (d α.castSucc).val = p - 1 := by
  have hlt_pow : ofPAryDigits p d < p ^ m := by
    rw [ofPAryDigits_snoc_eq_add, hd, ZMod.val_zero, zero_mul, add_zero]
    exact ofPAryDigits_lt_pow hp (fun α : Fin m ↦ d α.castSucc)
  have hL_eq : L = p ^ m := by
    rw [← hLd] at hlt_pow
    omega
  refine ⟨hL_eq, fun α ↦ ?_⟩
  have hinit_eq : ofPAryDigits p (fun β : Fin m ↦ d β.castSucc) = p ^ m - 1 := by
    have hfull : ofPAryDigits p d = p ^ m - 1 := by rw [← hLd, hL_eq]
    rwa [ofPAryDigits_snoc_eq_add, hd, ZMod.val_zero, zero_mul, add_zero] at hfull
  have hdig : (fun β : Fin m ↦ d β.castSucc) = pAryDigits p m (p ^ m - 1) := by
    rw [← hinit_eq, pAryDigits_ofPAryDigits hp]
  have hα : d α.castSucc = ((p - 1 : ℕ) : ZMod p) := by
    have h1 := congrFun hdig α
    rw [pAryDigits_pow_pred hp] at h1
    exact h1
  rw [hα, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.sub_lt hp Nat.zero_lt_one)]

/-- If `L - 1 = ofPAryDigits p d` with `d` supported below coordinate `k`, and `i < j < L` agree
in their most-significant digit and in all coordinates `< k`, then their common most-significant
digit has representative strictly below `(d (Fin.last m)).val`. -/
theorem last_digit_lt_of_digits_eq_below (hp : 0 < p) {L k i j : ℕ}
    {d : Fin (m + 1) → ZMod p} (hLd : L - 1 = ofPAryDigits p d)
    (hdk : ∀ α : Fin m, k ≤ α.val → d α.castSucc = 0)
    (hij : i < j) (hjL : j < L)
    (hlast : pAryDigits p (m + 1) i (Fin.last m) = pAryDigits p (m + 1) j (Fin.last m))
    (hbelow : ∀ α : Fin m, α.val < k →
      pAryDigits p (m + 1) i α.castSucc = pAryDigits p (m + 1) j α.castSucc) :
    (pAryDigits p (m + 1) i (Fin.last m)).val < (d (Fin.last m)).val := by
  have hd_lt : ofPAryDigits p d < p ^ (m + 1) := ofPAryDigits_lt_pow hp d
  have hj_le_d : j ≤ ofPAryDigits p d := by
    rw [← hLd]
    exact Nat.le_pred_of_lt hjL
  have hj_pow : j < p ^ (m + 1) := lt_of_le_of_lt hj_le_d hd_lt
  have hi_pow : i < p ^ (m + 1) := lt_trans hij hj_pow
  let xi : Fin m → ZMod p := fun α ↦ pAryDigits p (m + 1) i α.castSucc
  let xj : Fin m → ZMod p := fun α ↦ pAryDigits p (m + 1) j α.castSucc
  let dm : Fin m → ZMod p := fun α ↦ d α.castSucc
  let qi : ℕ := (pAryDigits p (m + 1) i (Fin.last m)).val
  let qj : ℕ := (pAryDigits p (m + 1) j (Fin.last m)).val
  have hqi_eq : qi = qj := congrArg ZMod.val hlast
  have hi_decomp : i = ofPAryDigits p xi + qi * p ^ m := by
    calc i
        = ofPAryDigits p (pAryDigits p (m + 1) i) := (ofPAryDigits_pAryDigits hp hi_pow).symm
      _ = ofPAryDigits p xi + qi * p ^ m := ofPAryDigits_snoc_eq_add p _
  have hj_decomp : j = ofPAryDigits p xj + qi * p ^ m := by
    calc j
        = ofPAryDigits p (pAryDigits p (m + 1) j) := (ofPAryDigits_pAryDigits hp hj_pow).symm
      _ = ofPAryDigits p xj + qj * p ^ m := ofPAryDigits_snoc_eq_add p _
      _ = ofPAryDigits p xj + qi * p ^ m := by rw [hqi_eq]
  have hd_decomp : ofPAryDigits p d = ofPAryDigits p dm + (d (Fin.last m)).val * p ^ m :=
    ofPAryDigits_snoc_eq_add p d
  by_contra hnot
  have hle : (d (Fin.last m)).val ≤ qi := Nat.le_of_not_lt hnot
  rcases eq_or_lt_of_le hle with hEq | hLt
  · have hxj_le : ofPAryDigits p xj ≤ ofPAryDigits p dm := by
      have h1 : ofPAryDigits p xj + qi * p ^ m ≤ ofPAryDigits p dm + qi * p ^ m := by
        rw [← hj_decomp, ← hEq, ← hd_decomp]
        exact hj_le_d
      exact Nat.le_of_add_le_add_right h1
    have hxi_lt : ofPAryDigits p xi < ofPAryDigits p xj := by
      have h1 : ofPAryDigits p xi + qi * p ^ m < ofPAryDigits p xj + qi * p ^ m := by
        rw [← hi_decomp, ← hj_decomp]
        exact hij
      exact Nat.lt_of_add_lt_add_right h1
    have hdm_lt : ofPAryDigits p dm < p ^ k := ofPAryDigits_lt_pow_of_eq_zero hp hdk
    have hxi_pow : ofPAryDigits p xi < p ^ k := lt_trans (lt_of_lt_of_le hxi_lt hxj_le) hdm_lt
    have hxj_pow : ofPAryDigits p xj < p ^ k := lt_of_le_of_lt hxj_le hdm_lt
    have hxy_eq : xi = xj := by
      ext α
      rcases lt_or_ge α.val k with hlt | hge
      · exact hbelow α hlt
      · rw [eq_zero_of_ofPAryDigits_lt_pow hp hxi_pow α hge,
          eq_zero_of_ofPAryDigits_lt_pow hp hxj_pow α hge]
    rw [hxy_eq] at hxi_lt
    exact lt_irrefl _ hxi_lt
  · have hd_lt_j : ofPAryDigits p d < j := by
      calc ofPAryDigits p d
          = ofPAryDigits p dm + (d (Fin.last m)).val * p ^ m := hd_decomp
        _ < p ^ m + (d (Fin.last m)).val * p ^ m :=
          Nat.add_lt_add_right (ofPAryDigits_lt_pow hp dm) _
        _ = ((d (Fin.last m)).val + 1) * p ^ m := by ring
        _ ≤ qi * p ^ m := Nat.mul_le_mul_right _ hLt
        _ ≤ ofPAryDigits p xj + qi * p ^ m := Nat.le_add_left _ _
        _ = j := hj_decomp.symm
    exact absurd (lt_of_lt_of_le hd_lt_j hj_le_d) (lt_irrefl _)

end PerturbationsAndBounds

section Witnesses

example :
    pAryDigits 3 3 19 = ![1, 0, 2] ∧ ofPAryDigits 3 (![1, 0, 2] : Fin 3 → ZMod 3) = 19 := by
  decide

example :
    let d : Fin 3 → ZMod 3 := ![2, 2, 0]
    3 ^ 2 ≤ 9 ∧ 9 < 3 ^ 3 ∧ 9 - 1 = ofPAryDigits 3 d ∧ d (Fin.last 2) = 0 ∧
      (9 = 3 ^ 2 ∧ ∀ α : Fin 2, (d α.castSucc).val = 3 - 1) := by
  decide

example :
    let d : Fin 3 → ZMod 3 := ![0, 0, 2]
    19 - 1 = ofPAryDigits 3 d ∧ (∀ α : Fin 2, 1 ≤ α.val → d α.castSucc = 0) ∧
      9 < 12 ∧ 12 < 19 ∧
      pAryDigits 3 3 9 (Fin.last 2) = pAryDigits 3 3 12 (Fin.last 2) ∧
      (∀ α : Fin 2, α.val < 1 → pAryDigits 3 3 9 α.castSucc = pAryDigits 3 3 12 α.castSucc) ∧
      (pAryDigits 3 3 9 (Fin.last 2)).val < (d (Fin.last 2)).val := by
  decide

end Witnesses

end PaperLib.InformationTheory.GolayComplementary
