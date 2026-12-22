module

public import PaperLib.Analysis.Holder.HilbertCurve.GrayCode
public import Mathlib.Data.Set.Function

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Multidimensional Hilbert Space-Filling Curves

This module defines the level-`n` discrete `d`-dimensional Hilbert curve
`PaperLib.HilbertCurve.hilbertDiscrete d n : Fin (2 ^ (d * n)) → (Fin d → Fin (2 ^ n))`
recursively via binary-reflected Gray-code orthants (`PaperLib.Nat.grayCode`) and Hamilton–Butz
child subcube coordinate frames (`PaperLib.HilbertCurve.hilbertChildFrameEquiv`), and establishes
all five structural properties: bijectivity (`PaperLib.HilbertCurve.hilbertDiscreteEquiv`), the
one-dimensional identity (`PaperLib.HilbertCurve.val_hilbertDiscrete_one`), boundary corner values
(`PaperLib.HilbertCurve.hilbertDiscrete_zero`, `PaperLib.HilbertCurve.hilbertDiscrete_last`),
dyadic subcube nesting across levels `m ≤ n`
(`PaperLib.HilbertCurve.hilbertDiscrete_div_two_pow`,
`PaperLib.HilbertCurve.hilbertDiscrete_subcube_bijOn`,
`PaperLib.HilbertCurve.hilbertDiscreteSubcubeEquiv`), and `ℓ¹`-lattice Hamiltonian adjacency
(`PaperLib.HilbertCurve.sum_abs_hilbertDiscrete_succ_sub`) under standard Lean axioms.

## Main definitions

* `PaperLib.HilbertCurve.hilbertReflectEquiv`, `PaperLib.HilbertCurve.hilbertChildFrameEquiv`:
  optional coordinate reflection and child subcube coordinate permutation/reflection automorphism
  `Φ̃_{d, q, n}` on `Fin d → Fin (2 ^ n)`.
* `PaperLib.HilbertCurve.hilbertDiscrete`, `PaperLib.HilbertCurve.hilbertDiscreteInv`,
  `PaperLib.HilbertCurve.hilbertDiscreteEquiv`: the level-`n` discrete `d`-dimensional Hilbert
  curve, its explicit inverse, and its bundled equivalence
  `Fin (2 ^ (d * n)) ≃ (Fin d → Fin (2 ^ n))`.
* `PaperLib.HilbertCurve.hilbertDiscreteSubcubeEquiv`: bundled bijection onto a level-`m` dyadic
  subcube.

## Main results

* `PaperLib.HilbertCurve.hilbertDiscrete_bijective`,
  `PaperLib.HilbertCurve.val_hilbertDiscrete_one`: bijectivity and one-dimensional identity
  `(H_{1, n}(k))_0 = k`.
* `PaperLib.HilbertCurve.hilbertDiscrete_zero`, `PaperLib.HilbertCurve.hilbertDiscrete_last`:
  start and end corners `(0, ..., 0)` and `(0, ..., 0, 2 ^ n - 1)`.
* `PaperLib.HilbertCurve.hilbertDiscrete_div_two_pow`,
  `PaperLib.HilbertCurve.hilbertDiscrete_subcube_bijOn`: dyadic subcube quotient law and bijection
  across levels `m ≤ n`.
* `PaperLib.HilbertCurve.sum_abs_hilbertDiscrete_succ_sub`: unit `ℓ¹`-lattice distance between
  consecutive vertices along `PaperLib.HilbertCurve.hilbertDiscrete`.

## References

* J. Alber and R. Niedermeier, *On Multidimensional Curves with Hilbert Property*, Theory Comput.
  Syst. **33** (2000), 295–312, DOI `10.1007/s002240010003`.
* M. Bader, *Space-Filling Curves*, Springer, 2012, DOI `10.1007/978-3-642-31046-1`.
* P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge University Press,
  1995, DOI `10.1017/cbo9780511623813`.
* H. Sagan, *Space-Filling Curves*, Springer, 1994, DOI `10.1007/978-1-4612-0871-6`.
* Michael Griebel, Marc Alexander Schweitzer, Lukas Troska, *A Dimension-Oblivious Domain
  Decomposition Method Based on Space-Filling Curves*, arXiv:2110.11211 (2023) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.HilbertCurve

/-! ### Arithmetic and binary reconstruction helpers -/

private lemma two_pow_mul_succ (d n : ℕ) : 2 ^ (d * (n + 1)) = 2 ^ d * 2 ^ (d * n) := by
  rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]

private lemma div_lt_two_pow_of_lt {d n k : ℕ} (hk : k < 2 ^ (d * (n + 1))) :
    k / 2 ^ (d * n) < 2 ^ d := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (d * n))]
  rwa [← two_pow_mul_succ]

private lemma sum_two_pow_lt (d : ℕ) (P : Fin d → Prop) [DecidablePred P] :
    (∑ j : Fin d, if P j then 2 ^ j.val else 0) < 2 ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    have hlow : (∑ i : Fin d, if P i.castSucc then 2 ^ i.val else 0) < 2 ^ d :=
      ih (fun i ↦ P i.castSucc)
    by_cases hlast : P (Fin.last d) <;> simp only [Fin.val_castSucc, Fin.val_last, hlast,
      ↓reduceIte, add_zero]
    · rw [Nat.pow_succ]; omega
    · exact lt_trans hlow (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self d))

private lemma testBit_sum_two_pow (d : ℕ) (P : Fin d → Prop) [DecidablePred P] (j : Fin d) :
    (∑ i : Fin d, if P i then 2 ^ i.val else 0).testBit j.val = decide (P j) := by
  induction d with
  | zero => exact j.elim0
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    set low := ∑ i : Fin d, if P i.castSucc then 2 ^ i.val else 0
    have hlow : low < 2 ^ d := sum_two_pow_lt d (fun i ↦ P i.castSucc)
    have hj_bound : j.val < d + 1 := j.isLt
    by_cases hlast : P (Fin.last d)
    · simp only [hlast, ↓reduceIte]
      by_cases hj : j.val < d
      · have hmod : (low + 2 ^ d) % 2 ^ d = low := by
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlow]
        have h1 := Nat.testBit_mod_two_pow (low + 2 ^ d) d j.val
        rw [hmod, decide_eq_true hj, Bool.true_and] at h1
        have hj_eq : (⟨j.val, hj⟩ : Fin d).castSucc = j := Fin.ext rfl
        rw [← h1]
        simpa [hj_eq] using ih (fun i ↦ P i.castSucc) ⟨j.val, hj⟩
      · have hj_val : j.val = d := by omega
        have hj_last : j = Fin.last d := Fin.ext hj_val
        have hdiv : (low + 2 ^ d) / 2 ^ d = 1 := by
          rw [Nat.add_div_right low (Nat.two_pow_pos d), Nat.div_eq_of_lt hlow, zero_add]
        rw [hj_val, Nat.testBit_eq_decide_div_mod_eq, hdiv, hj_last]
        simp [hlast]
    · simp only [hlast, ↓reduceIte, add_zero]
      by_cases hj : j.val < d
      · have hj_eq : (⟨j.val, hj⟩ : Fin d).castSucc = j := Fin.ext rfl
        simpa [hj_eq] using ih (fun i ↦ P i.castSucc) ⟨j.val, hj⟩
      · have hj_val : j.val = d := by omega
        have hj_last : j = Fin.last d := Fin.ext hj_val
        rw [hj_val, Nat.testBit_eq_false_of_lt hlow, hj_last]
        simp [hlast]

private lemma sum_two_pow_testBit_eq {d m : ℕ} (hm : m < 2 ^ d) :
    (∑ j : Fin d, if m.testBit j.val = true then 2 ^ j.val else 0) = m := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < d
  · simpa using testBit_sum_two_pow d (fun j ↦ m.testBit j.val = true) ⟨k, hk⟩
  · have hlt1 : (∑ j : Fin d, if m.testBit j.val = true then 2 ^ j.val else 0) < 2 ^ k :=
      lt_of_lt_of_le (sum_two_pow_lt d _) (Nat.pow_le_pow_right (by decide) (by omega))
    have hlt2 : m < 2 ^ k :=
      lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_eq_false_of_lt hlt1, Nat.testBit_eq_false_of_lt hlt2]

/-! ### Child subcube coordinate frame `Φ̃_{d, q, n}` -/

/-- Optional reflection `u ↦ 2 ^ n - 1 - u` on `Fin (2 ^ n)` controlled by `b : Bool`. -/
def hilbertReflectEquiv (n : ℕ) (b : Bool) : Fin (2 ^ n) ≃ Fin (2 ^ n) where
  toFun u := ⟨if b then 2 ^ n - 1 - u.val else u.val, by
    have hu : u.val < 2 ^ n := u.isLt
    cases b
    · exact hu
    · simp only [↓reduceIte]; omega⟩
  invFun u := ⟨if b then 2 ^ n - 1 - u.val else u.val, by
    have hu : u.val < 2 ^ n := u.isLt
    cases b
    · exact hu
    · simp only [↓reduceIte]; omega⟩
  left_inv u := by
    ext
    have hu : u.val < 2 ^ n := u.isLt
    cases b
    · rfl
    · simp only [↓reduceIte]; omega
  right_inv u := by
    ext
    have hu : u.val < 2 ^ n := u.isLt
    cases b
    · rfl
    · simp only [↓reduceIte]; omega

lemma hilbertReflectEquiv_def (n : ℕ) (b : Bool) (u : Fin (2 ^ n)) :
    (hilbertReflectEquiv n b u).val = if b then 2 ^ n - 1 - u.val else u.val := by rfl

/-- The discrete child subcube coordinate frame `Φ̃_{d, q, n}` on `Fin d → Fin (2 ^ n)`, applying
the cyclic coordinate permutation `Nat.hilbertCoordEquiv d q` followed by reflecting coordinate `j`
via `u ↦ 2 ^ n - 1 - u` whenever `(Nat.hilbertEntry q).testBit j.1 = true`. -/
def hilbertChildFrameEquiv (d q n : ℕ) : (Fin d → Fin (2 ^ n)) ≃ (Fin d → Fin (2 ^ n)) :=
  (Equiv.piCongrLeft' (fun _ ↦ Fin (2 ^ n)) (Nat.hilbertCoordEquiv d q)).trans
    (Equiv.piCongrRight fun j ↦ hilbertReflectEquiv n ((Nat.hilbertEntry q).testBit j.val))

lemma hilbertChildFrameEquiv_def (d q n : ℕ) :
    hilbertChildFrameEquiv d q n =
      (Equiv.piCongrLeft' (fun _ ↦ Fin (2 ^ n)) (Nat.hilbertCoordEquiv d q)).trans
        (Equiv.piCongrRight fun j ↦ hilbertReflectEquiv n
            ((Nat.hilbertEntry q).testBit j.val)) := by
  rfl

@[simp, grind =]
lemma val_hilbertChildFrameEquiv (d q n : ℕ) (y : Fin d → Fin (2 ^ n)) (j : Fin d) :
    (hilbertChildFrameEquiv d q n y j).val =
      if (Nat.hilbertEntry q).testBit j.val then
        2 ^ n - 1 - (y ((Nat.hilbertCoordEquiv d q).symm j)).val
      else
        (y ((Nat.hilbertCoordEquiv d q).symm j)).val := by
  rfl

private lemma val_hilbertChildFrameEquiv_zero (d q n : ℕ) (j : Fin d) :
    (hilbertChildFrameEquiv d q n 0 j).val =
      if (Nat.hilbertEntry q).testBit j.val then 2 ^ n - 1 else 0 := by
  simp

private lemma val_hilbertChildFrameEquiv_exit {d q n : ℕ} (hd : 1 ≤ d) (hq : q < 2 ^ d)
    (y : Fin d → Fin (2 ^ n))
    (hy : ∀ i : Fin d, (y i).val = if i.val = d - 1 then 2 ^ n - 1 else 0) (j : Fin d) :
    (hilbertChildFrameEquiv d q n y j).val =
      if (Nat.hilbertExit d q).testBit j.val then 2 ^ n - 1 else 0 := by
  rw [val_hilbertChildFrameEquiv, hy ((Nat.hilbertCoordEquiv d q).symm j),
    Nat.testBit_hilbertExit_eq_bne hd hq j]
  have hiff := Nat.hilbertCoordEquiv_symm_eq_pred_iff hd hq j
  by_cases hdir : j.val = Nat.hilbertDir d q
  · have hpred : ((Nat.hilbertCoordEquiv d q).symm j).val = d - 1 := hiff.mpr hdir
    simp only [hpred, hdir, decide_true, ↓reduceIte]
    cases (Nat.hilbertEntry q).testBit (Nat.hilbertDir d q) <;> simp
  · have hpred : ((Nat.hilbertCoordEquiv d q).symm j).val ≠ d - 1 := mt hiff.mp hdir
    simp only [hpred, hdir, decide_false, ↓reduceIte]
    cases (Nat.hilbertEntry q).testBit j.val <;> simp

private lemma sum_abs_hilbertChildFrameEquiv (d q n : ℕ) (y₁ y₂ : Fin d → Fin (2 ^ n)) :
    ∑ j : Fin d,
        |((hilbertChildFrameEquiv d q n y₁ j).val : ℤ) -
          ((hilbertChildFrameEquiv d q n y₂ j).val : ℤ)| =
      ∑ i : Fin d, |((y₁ i).val : ℤ) - ((y₂ i).val : ℤ)| := by
  have hrefl : ∀ j : Fin d,
      |((hilbertChildFrameEquiv d q n y₁ j).val : ℤ) -
          ((hilbertChildFrameEquiv d q n y₂ j).val : ℤ)| =
        |((y₁ ((Nat.hilbertCoordEquiv d q).symm j)).val : ℤ) -
          ((y₂ ((Nat.hilbertCoordEquiv d q).symm j)).val : ℤ)| := by
    intro j
    rw [val_hilbertChildFrameEquiv, val_hilbertChildFrameEquiv]
    set a := (y₁ ((Nat.hilbertCoordEquiv d q).symm j)).val
    set b := (y₂ ((Nat.hilbertCoordEquiv d q).symm j)).val
    have ha : a < 2 ^ n := (y₁ _).isLt
    have hb : b < 2 ^ n := (y₂ _).isLt
    cases (Nat.hilbertEntry q).testBit j.val
    · simp
    · simp only [↓reduceIte]
      have hcast :
          ((2 ^ n - 1 - a : ℕ) : ℤ) - ((2 ^ n - 1 - b : ℕ) : ℤ) = -((a : ℤ) - (b : ℤ)) := by
        omega
      rw [hcast, abs_neg]
  simp_rw [hrefl]
  exact Equiv.sum_comp (Nat.hilbertCoordEquiv d q).symm
    (fun i : Fin d ↦ |((y₁ i).val : ℤ) - ((y₂ i).val : ℤ)|)

private lemma div_two_pow_reflect {m n u : ℕ} (hmn : m ≤ n) (hu : u < 2 ^ n) :
    (2 ^ n - 1 - u) / 2 ^ (n - m) = 2 ^ m - 1 - u / 2 ^ (n - m) := by
  set l := n - m
  have hpow : 2 ^ n = 2 ^ m * 2 ^ l := by
    have hn : n = m + l := by omega
    rw [hn, Nat.pow_add]
  have hpos : 0 < 2 ^ l := Nat.two_pow_pos l
  have hq_lt : u / 2 ^ l < 2 ^ m := by
    rw [Nat.div_lt_iff_lt_mul hpos, ← hpow]
    exact hu
  have hdiv_mod : u = 2 ^ l * (u / 2 ^ l) + u % 2 ^ l := (Nat.div_add_mod u (2 ^ l)).symm
  have hdecomp : 2 ^ n - 1 - u =
      (2 ^ l - 1 - u % 2 ^ l) + 2 ^ l * (2 ^ m - 1 - u / 2 ^ l) := by
    have hmul : 2 ^ n = 2 ^ l * (u / 2 ^ l) + 2 ^ l * (2 ^ m - 1 - u / 2 ^ l) + 2 ^ l := by
      have hsum : u / 2 ^ l + (2 ^ m - 1 - u / 2 ^ l) + 1 = 2 ^ m := by omega
      calc
        2 ^ n = 2 ^ l * 2 ^ m := by rw [hpow, mul_comm]
        _ = 2 ^ l * (u / 2 ^ l + (2 ^ m - 1 - u / 2 ^ l) + 1) := by rw [hsum]
        _ = 2 ^ l * (u / 2 ^ l) + 2 ^ l * (2 ^ m - 1 - u / 2 ^ l) + 2 ^ l := by ring
    omega
  rw [hdecomp, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega), zero_add]

/-! ### Level-`n` discrete `d`-dimensional Hilbert curve and explicit inverse -/

/-- The level-`n` discrete `d`-dimensional Hilbert curve
`H_{d, n} : Fin (2 ^ (d * n)) → (Fin d → Fin (2 ^ n))`. -/
def hilbertDiscrete (d : ℕ) : ∀ n : ℕ, Fin (2 ^ (d * n)) → (Fin d → Fin (2 ^ n))
  | 0, _ => fun _ ↦ ⟨0, by decide⟩
  | n + 1, k =>
    let q := k.val / 2 ^ (d * n)
    let r : Fin (2 ^ (d * n)) := ⟨k.val % 2 ^ (d * n), Nat.mod_lt _ (Nat.two_pow_pos (d * n))⟩
    let z := hilbertChildFrameEquiv d q n (hilbertDiscrete d n r)
    fun j ↦
      ⟨2 ^ n * (if (Nat.grayCode q).testBit j.val then 1 else 0) + (z j).val, by
        have hz : (z j).val < 2 ^ n := (z j).isLt
        rw [Nat.pow_succ]
        split_ifs <;> omega⟩

@[simp, grind =]
lemma hilbertDiscrete_level_zero (d : ℕ) (k : Fin (2 ^ (d * 0))) :
    hilbertDiscrete d 0 k = fun _ ↦ ⟨0, by decide⟩ := by rfl

lemma hilbertDiscrete_succ_apply (d n : ℕ) (k : Fin (2 ^ (d * (n + 1)))) (j : Fin d) :
    (hilbertDiscrete d (n + 1) k j).val =
      2 ^ n * (if (Nat.grayCode (k.val / 2 ^ (d * n))).testBit j.val then 1 else 0) +
        (hilbertChildFrameEquiv d (k.val / 2 ^ (d * n)) n
          (hilbertDiscrete d n ⟨k.val % 2 ^ (d * n), Nat.mod_lt _ (Nat.two_pow_pos (d * n))⟩)
          j).val := by
  rfl

/-- Explicit inverse `H_{d, n}⁻¹ : (Fin d → Fin (2 ^ n)) → Fin (2 ^ (d * n))` of the discrete
Hilbert curve. -/
def hilbertDiscreteInv (d : ℕ) : ∀ n : ℕ, (Fin d → Fin (2 ^ n)) → Fin (2 ^ (d * n))
  | 0, _ => ⟨0, by simp⟩
  | n + 1, x =>
    let gVal := ∑ j : Fin d, if 2 ^ n ≤ (x j).val then 2 ^ j.val else 0
    let q := Nat.grayCodeInv gVal
    let z : Fin d → Fin (2 ^ n) := fun j ↦ ⟨(x j).val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
    let r := hilbertDiscreteInv d n ((hilbertChildFrameEquiv d q n).symm z)
    ⟨q * 2 ^ (d * n) + r.val, by
      have hg : gVal < 2 ^ d := sum_two_pow_lt d (fun j ↦ 2 ^ n ≤ (x j).val)
      have hq : q < 2 ^ d := Nat.grayCodeInv_lt_two_pow_iff.mpr hg
      have hr : r.val < 2 ^ (d * n) := r.isLt
      rw [two_pow_mul_succ]
      have hle : q + 1 ≤ 2 ^ d := hq
      calc
        q * 2 ^ (d * n) + r.val < q * 2 ^ (d * n) + 2 ^ (d * n) := by omega
        _ = (q + 1) * 2 ^ (d * n) := by ring
        _ ≤ 2 ^ d * 2 ^ (d * n) := Nat.mul_le_mul_right _ hle⟩

lemma hilbertDiscreteInv_zero (d : ℕ) (x : Fin d → Fin (2 ^ 0)) :
    hilbertDiscreteInv d 0 x = ⟨0, by simp⟩ := by rfl

/-! ### Bijectivity and bundled equivalence ( (i)) -/

@[simp, grind =]
theorem hilbertDiscreteInv_hilbertDiscrete (d n : ℕ) (k : Fin (2 ^ (d * n))) :
    hilbertDiscreteInv d n (hilbertDiscrete d n k) = k := by
  induction n with
  | zero =>
    ext
    have hk : k.val < 1 := by simpa using k.isLt
    rw [hilbertDiscreteInv_zero]; dsimp only; omega
  | succ n ih =>
    ext
    simp only [hilbertDiscreteInv]
    set q := k.val / 2 ^ (d * n)
    set r : Fin (2 ^ (d * n)) := ⟨k.val % 2 ^ (d * n), Nat.mod_lt _ (Nat.two_pow_pos (d * n))⟩
    have hq_lt : q < 2 ^ d := div_lt_two_pow_of_lt k.isLt
    set z := hilbertChildFrameEquiv d q n (hilbertDiscrete d n r)
    have hhigh : ∀ j : Fin d,
        (2 ^ n ≤ (hilbertDiscrete d (n + 1) k j).val) ↔ (Nat.grayCode q).testBit j.val = true := by
      intro j
      rw [hilbertDiscrete_succ_apply]
      change 2 ^ n ≤ 2 ^ n * (if (Nat.grayCode q).testBit j.val then 1 else 0) + (z j).val ↔ _
      cases (Nat.grayCode q).testBit j.val <;> simp
    have hgVal :
        (∑ j : Fin d, if 2 ^ n ≤ (hilbertDiscrete d (n + 1) k j).val then 2 ^ j.val else 0) =
          Nat.grayCode q := by
      have hcongr :
          (∑ j : Fin d, if 2 ^ n ≤ (hilbertDiscrete d (n + 1) k j).val then 2 ^ j.val else 0) =
            ∑ j : Fin d, if (Nat.grayCode q).testBit j.val = true then 2 ^ j.val else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h : (Nat.grayCode q).testBit j.val = true
        · simp [h, (hhigh j).mpr h]
        · simp [h, mt (hhigh j).mp h]
      rw [hcongr, sum_two_pow_testBit_eq (Nat.grayCode_lt_two_pow_iff.mpr hq_lt)]
    have hlow :
        (fun j : Fin d ↦
          (⟨(hilbertDiscrete d (n + 1) k j).val % 2 ^ n,
            Nat.mod_lt _ (Nat.two_pow_pos n)⟩ : Fin (2 ^ n))) = z := by
      funext j; ext
      rw [hilbertDiscrete_succ_apply]
      change (2 ^ n * (if (Nat.grayCode q).testBit j.val then 1 else 0) + (z j).val) % 2 ^ n =
          (z j).val
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (z j).isLt]
    rw [hgVal, Nat.grayCodeInv_grayCode, hlow, Equiv.symm_apply_apply, ih r]
    have hdiv_mod : 2 ^ (d * n) * q + r.val = k.val := Nat.div_add_mod k.val (2 ^ (d * n))
    linarith

@[simp, grind =]
theorem hilbertDiscrete_hilbertDiscreteInv (d n : ℕ) (x : Fin d → Fin (2 ^ n)) :
    hilbertDiscrete d n (hilbertDiscreteInv d n x) = x := by
  induction n with
  | zero =>
    funext j; ext
    have hxj : (x j).val < 1 := (x j).isLt
    rw [hilbertDiscrete_level_zero]; dsimp only; omega
  | succ n ih =>
    funext j; ext
    set gVal := ∑ i : Fin d, if 2 ^ n ≤ (x i).val then 2 ^ i.val else 0
    set q := Nat.grayCodeInv gVal
    set z : Fin d → Fin (2 ^ n) := fun i ↦ ⟨(x i).val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
    set r := hilbertDiscreteInv d n ((hilbertChildFrameEquiv d q n).symm z)
    have hpos : 0 < 2 ^ (d * n) := Nat.two_pow_pos (d * n)
    have hdiv : (hilbertDiscreteInv d (n + 1) x).val / 2 ^ (d * n) = q := by
      change (q * 2 ^ (d * n) + r.val) / 2 ^ (d * n) = q
      rw [Nat.mul_comm q, Nat.mul_add_div hpos, Nat.div_eq_of_lt r.isLt, add_zero]
    have hmod :
        (⟨(hilbertDiscreteInv d (n + 1) x).val % 2 ^ (d * n),
          Nat.mod_lt _ hpos⟩ : Fin (2 ^ (d * n))) = r := by
      ext
      change (q * 2 ^ (d * n) + r.val) % 2 ^ (d * n) = r.val
      rw [Nat.mul_comm q, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    rw [hilbertDiscrete_succ_apply, hdiv, hmod]
    have hy : hilbertDiscrete d n r = (hilbertChildFrameEquiv d q n).symm z := ih _
    rw [hy, Equiv.apply_symm_apply]
    have hbit : (Nat.grayCode q).testBit j.val = decide (2 ^ n ≤ (x j).val) := by
      rw [Nat.grayCode_grayCodeInv gVal]
      exact testBit_sum_two_pow d (fun i ↦ 2 ^ n ≤ (x i).val) j
    rw [hbit]
    change 2 ^ n * (if decide (2 ^ n ≤ (x j).val) = true then 1 else 0) + (x j).val % 2 ^ n =
        (x j).val
    have hxj : (x j).val < 2 ^ n * 2 := by simpa [Nat.pow_succ] using (x j).isLt
    have hdm := Nat.div_add_mod (x j).val (2 ^ n)
    by_cases hle : 2 ^ n ≤ (x j).val
    · have hdiv1 : (x j).val / 2 ^ n = 1 := by
        apply Nat.le_antisymm
        · have hlt2 : (x j).val / 2 ^ n < 2 :=
            (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)).mpr (by linarith)
          omega
        · exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos n)).mpr (by simpa using hle)
      rw [hdiv1] at hdm
      simp only [hle, decide_true, ↓reduceIte]
      linarith
    · have hdiv0 : (x j).val / 2 ^ n = 0 := Nat.div_eq_of_lt (by omega)
      rw [hdiv0] at hdm
      simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
      linarith

/-- For every `d, n : ℕ`, the level-`n` discrete `d`-dimensional Hilbert curve is a bijection
from `Fin (2 ^ (d * n))` onto `Fin d → Fin (2 ^ n)`. -/
theorem hilbertDiscrete_bijective (d n : ℕ) : Function.Bijective (hilbertDiscrete d n) :=
  ⟨Function.LeftInverse.injective (hilbertDiscreteInv_hilbertDiscrete d n),
    Function.RightInverse.surjective (hilbertDiscrete_hilbertDiscreteInv d n)⟩

/-- The level-`n` discrete `d`-dimensional Hilbert curve bundled as an equivalence
`Fin (2 ^ (d * n)) ≃ (Fin d → Fin (2 ^ n))`. -/
def hilbertDiscreteEquiv (d n : ℕ) : Fin (2 ^ (d * n)) ≃ (Fin d → Fin (2 ^ n)) where
  toFun := hilbertDiscrete d n
  invFun := hilbertDiscreteInv d n
  left_inv := hilbertDiscreteInv_hilbertDiscrete d n
  right_inv := hilbertDiscrete_hilbertDiscreteInv d n

lemma hilbertDiscreteEquiv_def (d n : ℕ) (k : Fin (2 ^ (d * n))) :
    hilbertDiscreteEquiv d n k = hilbertDiscrete d n k := by rfl

@[simp, grind =]
lemma hilbertDiscreteEquiv_apply (d n : ℕ) (k : Fin (2 ^ (d * n))) :
    hilbertDiscreteEquiv d n k = hilbertDiscrete d n k := by rfl

@[simp, grind =]
lemma hilbertDiscreteEquiv_symm_apply (d n : ℕ) (x : Fin d → Fin (2 ^ n)) :
    (hilbertDiscreteEquiv d n).symm x = hilbertDiscreteInv d n x := by rfl

/-! ### One-dimensional identity ( (ii)) -/

/-- In dimension `d = 1`, `H_{1, n}` is the identity map `k ↦ (k)`. -/
@[simp, grind =]
theorem val_hilbertDiscrete_one (n : ℕ) (k : Fin (2 ^ (1 * n))) :
    (hilbertDiscrete 1 n k 0).val = k.val := by
  induction n with
  | zero =>
    have hk : k.val < 1 := k.isLt
    rw [hilbertDiscrete_level_zero]; dsimp only; omega
  | succ n ih =>
    rw [hilbertDiscrete_succ_apply, val_hilbertChildFrameEquiv]
    have hq : k.val / 2 ^ (1 * n) < 2 := div_lt_two_pow_of_lt k.isLt
    have hentry : Nat.hilbertEntry (k.val / 2 ^ (1 * n)) = 0 := Nat.hilbertEntry_of_lt_two hq
    have hcoord : (Nat.hilbertCoordEquiv 1 (k.val / 2 ^ (1 * n))).symm 0 = 0 :=
      Subsingleton.elim _ _
    rw [hentry, hcoord, ih]
    have hq' : k.val / 2 ^ n < 2 := by simpa using hq
    simp only [Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, Fin.val_zero, one_mul]
    rw [Nat.testBit_zero_grayCode_of_lt_two hq']
    exact Nat.div_add_mod k.val (2 ^ n)

theorem hilbertDiscrete_one_apply (n : ℕ) (k : Fin (2 ^ (1 * n))) (j : Fin 1) :
    (hilbertDiscrete 1 n k j).val = k.val := by
  rw [Subsingleton.elim j 0, val_hilbertDiscrete_one]

/-! ### Endpoints ( (iii)) -/

/-- At `k = 0`, the discrete Hilbert curve starts at the origin `(0, ..., 0)`. -/
@[simp, grind =]
theorem hilbertDiscrete_zero (d n : ℕ) :
    hilbertDiscrete d n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext j; ext
    rw [hilbertDiscrete_succ_apply]
    simp only [Fin.val_zero, Nat.zero_div, Nat.zero_mod, Nat.grayCode_zero, Nat.zero_testBit,
      Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]
    have h0 : (⟨0, Nat.two_pow_pos (d * n)⟩ : Fin (2 ^ (d * n))) = 0 := rfl
    rw [h0, ih, val_hilbertChildFrameEquiv_zero]
    simp

/-- For `d ≥ 1`, at `k = 2 ^ (d * n) - 1`, the discrete Hilbert curve terminates at the corner
`(0, ..., 0, 2 ^ n - 1)`. -/
theorem hilbertDiscrete_last {d n : ℕ} (hd : 1 ≤ d) (j : Fin d) :
    (hilbertDiscrete d n ⟨2 ^ (d * n) - 1, Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos⟩ j).val =
      if j.val = d - 1 then 2 ^ n - 1 else 0 := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    set N := 2 ^ (d * n)
    have hN : 1 ≤ N := Nat.one_le_two_pow
    have h2d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hdecomp : 2 ^ (d * (n + 1)) - 1 = (2 ^ d - 1) * N + (N - 1) := by
      have hmul : 2 ^ (d * (n + 1)) = (2 ^ d - 1) * N + N := by
        calc
          2 ^ (d * (n + 1)) = 2 ^ d * N := two_pow_mul_succ d n
          _ = (2 ^ d - 1 + 1) * N := by congr 1; omega
          _ = (2 ^ d - 1) * N + N := by ring
      omega
    have hdiv : (2 ^ (d * (n + 1)) - 1) / N = 2 ^ d - 1 := by
      rw [hdecomp, Nat.mul_comm, Nat.mul_add_div (Nat.pos_of_ne_zero (by omega)),
        Nat.div_eq_of_lt (by omega), add_zero]
    have hmod : (2 ^ (d * (n + 1)) - 1) % N = N - 1 := by
      rw [hdecomp, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hilbertDiscrete_succ_apply]
    simp only [show (2 ^ (d * (n + 1)) - 1) / 2 ^ (d * n) = 2 ^ d - 1 from hdiv,
      show (⟨(2 ^ (d * (n + 1)) - 1) % 2 ^ (d * n),
        Nat.mod_lt _ (Nat.two_pow_pos (d * n))⟩ : Fin (2 ^ (d * n))) =
        ⟨2 ^ (d * n) - 1, Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos⟩ from Fin.ext hmod]
    have hq_lt : 2 ^ d - 1 < 2 ^ d := by omega
    rw [val_hilbertChildFrameEquiv_exit hd hq_lt _ (fun i ↦ ih i) j,
      Nat.hilbertExit_two_pow_sub_one, Nat.testBit_grayCode_two_pow_sub_one hd,
      Nat.testBit_two_pow]
    by_cases hj : j.val = d - 1
    · have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [decide_eq_true hj, decide_eq_true hj.symm]
      simp only [hj, ↓reduceIte, Nat.pow_succ]; omega
    · have hne : d - 1 ≠ j.val := Ne.symm hj
      simp [hj, hne]

/-! ### Dyadic subcube nesting ( (iv)) -/

/-- Coarse-graining quotient identity across resolutions `m ≤ n`: dividing each coordinate of
`H_{d, n}(k)` by `2 ^ (n - m)` recovers `H_{d, m}(⌊k / 2 ^ (d * (n - m))⌋)`. -/
theorem hilbertDiscrete_div_two_pow {d m n : ℕ} (hmn : m ≤ n) (k : Fin (2 ^ (d * n)))
    (j : Fin d) :
    (hilbertDiscrete d n k j).val / 2 ^ (n - m) =
      (hilbertDiscrete d m
        ⟨k.val / 2 ^ (d * (n - m)), by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, ← Nat.mul_add,
            Nat.add_sub_of_le hmn]
          exact k.isLt⟩ j).val := by
  induction m generalizing n j with
  | zero =>
    simp [Nat.div_eq_of_lt (hilbertDiscrete d n k j).isLt]
  | succ m ih =>
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hmn' : m ≤ n' := by omega
    have hsub : n' + 1 - (m + 1) = n' - m := Nat.succ_sub_succ n' m
    set l := n' - m
    set kval : ℕ := k.val
    have hpow_split : 2 ^ (d * n') = 2 ^ (d * m) * 2 ^ (d * l) := by
      rw [← Nat.pow_add, ← Nat.mul_add, Nat.add_sub_of_le hmn']
    have hq_eq : kval / 2 ^ (d * l) / 2 ^ (d * m) = kval / 2 ^ (d * n') := by
      rw [Nat.div_div_eq_div_mul, mul_comm, ← hpow_split]
    have hr_eq : kval / 2 ^ (d * l) % 2 ^ (d * m) = (kval % 2 ^ (d * n')) / 2 ^ (d * l) := by
      have hdm := (Nat.div_add_mod kval (2 ^ (d * n'))).symm
      conv_lhs => rw [hdm, hpow_split]
      have hmul_assoc :
          2 ^ (d * m) * 2 ^ (d * l) * (kval / (2 ^ (d * m) * 2 ^ (d * l))) =
            2 ^ (d * l) * (2 ^ (d * m) * (kval / (2 ^ (d * m) * 2 ^ (d * l)))) := by ring
      rw [hmul_assoc, Nat.mul_add_div (Nat.two_pow_pos (d * l)), Nat.mul_add_mod]
      have hlt_rem : kval % (2 ^ (d * m) * 2 ^ (d * l)) / 2 ^ (d * l) < 2 ^ (d * m) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (d * l)), mul_comm]
        exact Nat.mod_lt _ (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
      rw [Nat.mod_eq_of_lt hlt_rem, ← hpow_split]
    rw [hilbertDiscrete_succ_apply, hilbertDiscrete_succ_apply]
    simp only [hsub]
    set q := kval / 2 ^ (d * n')
    set r : Fin (2 ^ (d * n')) := ⟨kval % 2 ^ (d * n'), Nat.mod_lt _ (Nat.two_pow_pos (d * n'))⟩
    set z := hilbertChildFrameEquiv d q n' (hilbertDiscrete d n' r)
    set zval : ℕ := (z j).val
    have hpow_nl : 2 ^ n' = 2 ^ l * 2 ^ m := by
      have hn' : n' = l + m := by omega
      rw [hn', Nat.pow_add]
    have hdiv_outer :
        (2 ^ n' * (if (Nat.grayCode q).testBit j.val then 1 else 0) + zval) / 2 ^ l =
          2 ^ m * (if (Nat.grayCode q).testBit j.val then 1 else 0) + zval / 2 ^ l := by
      rw [hpow_nl, mul_assoc, Nat.mul_add_div (Nat.two_pow_pos l)]
    change (2 ^ n' * (if (Nat.grayCode q).testBit j.val then 1 else 0) + zval) / 2 ^ l = _
    have hr_fin :
        (⟨kval / 2 ^ (d * l) % 2 ^ (d * m), Nat.mod_lt _ (Nat.two_pow_pos (d * m))⟩ :
          Fin (2 ^ (d * m))) =
          ⟨r.val / 2 ^ (d * l), by
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, ← Nat.mul_add,
              Nat.add_sub_of_le hmn']
            exact r.isLt⟩ := Fin.ext hr_eq
    rw [hdiv_outer, hq_eq, hr_fin]
    congr 1
    change (z j).val / 2 ^ l = _
    rw [val_hilbertChildFrameEquiv, val_hilbertChildFrameEquiv]
    set i := (Nat.hilbertCoordEquiv d q).symm j
    have hi_ih := ih hmn' r i
    cases (Nat.hilbertEntry q).testBit j.val
    · exact hi_ih
    · simp only [↓reduceIte]
      rw [div_two_pow_reflect hmn' (hilbertDiscrete d n' r i).isLt, hi_ih]

lemma hilbertDiscrete_subcube_index_lt {d m n : ℕ} (hmn : m ≤ n) (p : Fin (2 ^ (d * m)))
    (s : Fin (2 ^ (d * (n - m)))) :
    p.val * 2 ^ (d * (n - m)) + s.val < 2 ^ (d * n) := by
  have hpow : 2 ^ (d * n) = 2 ^ (d * m) * 2 ^ (d * (n - m)) := by
    rw [← Nat.pow_add, ← Nat.mul_add, Nat.add_sub_of_le hmn]
  rw [hpow]
  have hp : p.val + 1 ≤ 2 ^ (d * m) := p.isLt
  have hs : s.val < 2 ^ (d * (n - m)) := s.isLt
  calc
    p.val * 2 ^ (d * (n - m)) + s.val < p.val * 2 ^ (d * (n - m)) + 2 ^ (d * (n - m)) := by omega
    _ = (p.val + 1) * 2 ^ (d * (n - m)) := by ring
    _ ≤ 2 ^ (d * m) * 2 ^ (d * (n - m)) := Nat.mul_le_mul_right _ hp

/-- Coordinate bounds for points in the `p`-th level-`m` dyadic subcube at resolution `n ≥ m`. -/
theorem hilbertDiscrete_subcube_bounds {d m n : ℕ} (hmn : m ≤ n) (p : Fin (2 ^ (d * m)))
    (s : Fin (2 ^ (d * (n - m)))) (j : Fin d) :
    2 ^ (n - m) * (hilbertDiscrete d m p j).val ≤
        (hilbertDiscrete d n ⟨p.val * 2 ^ (d * (n - m)) + s.val,
          hilbertDiscrete_subcube_index_lt hmn p s⟩ j).val ∧
      (hilbertDiscrete d n ⟨p.val * 2 ^ (d * (n - m)) + s.val,
          hilbertDiscrete_subcube_index_lt hmn p s⟩ j).val <
        2 ^ (n - m) * ((hilbertDiscrete d m p j).val + 1) := by
  set k : Fin (2 ^ (d * n)) :=
    ⟨p.val * 2 ^ (d * (n - m)) + s.val, hilbertDiscrete_subcube_index_lt hmn p s⟩
  have hk_div : k.val / 2 ^ (d * (n - m)) = p.val := by
    change (p.val * 2 ^ (d * (n - m)) + s.val) / 2 ^ (d * (n - m)) = p.val
    rw [Nat.mul_comm p.val, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt s.isLt, add_zero]
  have hdiv := hilbertDiscrete_div_two_pow hmn k j
  have hp_eq :
      (⟨k.val / 2 ^ (d * (n - m)), by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, ← Nat.mul_add,
          Nat.add_sub_of_le hmn]
        exact k.isLt⟩ : Fin (2 ^ (d * m))) = p := Fin.ext hk_div
  rw [hp_eq] at hdiv
  have hdm := Nat.div_add_mod (hilbertDiscrete d n k j).val (2 ^ (n - m))
  have hrem := Nat.mod_lt (hilbertDiscrete d n k j).val (Nat.two_pow_pos (n - m))
  rw [hdiv] at hdm
  have hmul : 2 ^ (n - m) * ((hilbertDiscrete d m p j).val + 1) =
      2 ^ (n - m) * (hilbertDiscrete d m p j).val + 2 ^ (n - m) := by ring
  change 2 ^ (n - m) * (hilbertDiscrete d m p j).val ≤ (hilbertDiscrete d n k j).val ∧
    (hilbertDiscrete d n k j).val < 2 ^ (n - m) * ((hilbertDiscrete d m p j).val + 1)
  rw [hmul]
  omega

/-- Dyadic subcube nesting: for `m ≤ n` and `p : Fin (2 ^ (d * m))`, the contiguous block
`s ↦ H_{d, n}(p * 2 ^ (d * (n - m)) + s)` bijects `Fin (2 ^ (d * (n - m)))` onto the discrete
subcube `∏ j, [2 ^ (n - m) H_{d, m}(p)_j, 2 ^ (n - m) (H_{d, m}(p)_j + 1))`. -/
theorem hilbertDiscrete_subcube_bijOn {d m n : ℕ} (hmn : m ≤ n) (p : Fin (2 ^ (d * m))) :
    Set.BijOn
      (fun s : Fin (2 ^ (d * (n - m))) ↦
        hilbertDiscrete d n ⟨p.val * 2 ^ (d * (n - m)) + s.val,
          hilbertDiscrete_subcube_index_lt hmn p s⟩)
      Set.univ
      {x : Fin d → Fin (2 ^ n) | ∀ j : Fin d,
        2 ^ (n - m) * (hilbertDiscrete d m p j).val ≤ (x j).val ∧
          (x j).val < 2 ^ (n - m) * ((hilbertDiscrete d m p j).val + 1)} := by
  refine ⟨fun s _ j ↦ hilbertDiscrete_subcube_bounds hmn p s j, ?_, ?_⟩
  · intro s₁ _ s₂ _ heq
    have hinj := (hilbertDiscrete_bijective d n).injective heq
    have hval := congr_arg Fin.val hinj
    dsimp only at hval
    exact Fin.ext (by omega)
  · intro x hx
    obtain ⟨k, rfl⟩ := (hilbertDiscrete_bijective d n).surjective x
    set p' : Fin (2 ^ (d * m)) :=
      ⟨k.val / 2 ^ (d * (n - m)), by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, ← Nat.mul_add,
          Nat.add_sub_of_le hmn]
        exact k.isLt⟩
    have hp_eq : p' = p := by
      apply (hilbertDiscrete_bijective d m).injective
      funext j; ext
      rw [← hilbertDiscrete_div_two_pow hmn k j]
      obtain ⟨hlo, hhi⟩ := hx j
      apply Nat.le_antisymm
      · have hlt : (hilbertDiscrete d n k j).val / 2 ^ (n - m) < (hilbertDiscrete d m p j).val +
          1 := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), mul_comm]
          exact hhi
        omega
      · exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by rw [mul_comm]; exact hlo)
    let s : Fin (2 ^ (d * (n - m))) := ⟨k.val % 2 ^ (d * (n - m)), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    refine ⟨s, Set.mem_univ s, congr_arg (hilbertDiscrete d n) (Fin.ext ?_)⟩
    have hval : k.val / 2 ^ (d * (n - m)) = p.val := congr_arg Fin.val hp_eq
    have hdm := Nat.div_add_mod k.val (2 ^ (d * (n - m)))
    rw [hval, mul_comm] at hdm
    exact hdm

/-- Bundled equivalence form of dyadic subcube nesting across levels `m ≤ n`. -/
noncomputable def hilbertDiscreteSubcubeEquiv {d m n : ℕ} (hmn : m ≤ n) (p : Fin (2 ^ (d * m))) :
    Fin (2 ^ (d * (n - m))) ≃
      {x : Fin d → Fin (2 ^ n) // ∀ j : Fin d,
        2 ^ (n - m) * (hilbertDiscrete d m p j).val ≤ (x j).val ∧
          (x j).val < 2 ^ (n - m) * ((hilbertDiscrete d m p j).val + 1)} :=
  (Equiv.Set.univ (Fin (2 ^ (d * (n - m))))).symm.trans
    (hilbertDiscrete_subcube_bijOn hmn p).equiv

lemma hilbertDiscreteSubcubeEquiv_def {d m n : ℕ} (hmn : m ≤ n) (p : Fin (2 ^ (d * m))) :
    hilbertDiscreteSubcubeEquiv hmn p =
      (Equiv.Set.univ (Fin (2 ^ (d * (n - m))))).symm.trans
        (hilbertDiscrete_subcube_bijOn hmn p).equiv := by rfl

@[simp, grind =]
lemma val_hilbertDiscreteSubcubeEquiv_apply {d m n : ℕ} (hmn : m ≤ n) (p : Fin (2 ^ (d * m)))
    (s : Fin (2 ^ (d * (n - m)))) :
    (hilbertDiscreteSubcubeEquiv hmn p s).val =
      hilbertDiscrete d n ⟨p.val * 2 ^ (d * (n - m)) + s.val,
        hilbertDiscrete_subcube_index_lt hmn p s⟩ := by rfl

/-! ### `ℓ¹`-lattice Hamiltonian adjacency ( (v)) -/

/-- For `d ≥ 1` and every `0 ≤ k < 2 ^ (d * n) - 1`, consecutive points `H_{d, n}(k)` and
`H_{d, n}(k + 1)` lie at unit `ℓ¹`-lattice distance. -/
theorem sum_abs_hilbertDiscrete_succ_sub {d n k : ℕ} (hd : 1 ≤ d) (hk : k + 1 < 2 ^ (d * n)) :
    ∑ j : Fin d,
      |((hilbertDiscrete d n ⟨k + 1, hk⟩ j).val : ℤ) -
        ((hilbertDiscrete d n ⟨k, lt_trans (Nat.lt_succ_self k) hk⟩ j).val : ℤ)| = 1 := by
  induction n generalizing k with
  | zero => simp at hk
  | succ n ih =>
    set N := 2 ^ (d * n)
    have hN_pos : 0 < N := Nat.two_pow_pos (d * n)
    set q := k / N
    set r := k % N
    have hk_decomp : k = q * N + r := by
      have h := (Nat.div_add_mod k N).symm
      rwa [mul_comm] at h
    have hr_lt : r < N := Nat.mod_lt k hN_pos
    by_cases hr_succ : r + 1 < N
    · have hk1 : k + 1 = N * q + (r + 1) := by linarith
      have hdiv_succ : (k + 1) / N = q := by
        rw [hk1, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt hr_succ, add_zero]
      have hmod_succ : (k + 1) % N = r + 1 := by
        rw [hk1, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_succ]
      have hdiff : ∀ j : Fin d,
          |((hilbertDiscrete d (n + 1) ⟨k + 1, hk⟩ j).val : ℤ) -
              ((hilbertDiscrete d (n + 1) ⟨k, lt_trans (Nat.lt_succ_self k) hk⟩ j).val : ℤ)| =
            |((hilbertChildFrameEquiv d q n (hilbertDiscrete d n ⟨r + 1, hr_succ⟩) j).val : ℤ) -
              ((hilbertChildFrameEquiv d q n (hilbertDiscrete d n ⟨r, hr_lt⟩) j).val : ℤ)| := by
        intro j
        rw [hilbertDiscrete_succ_apply, hilbertDiscrete_succ_apply]
        simp only [show (k + 1) / 2 ^ (d * n) = q from hdiv_succ,
          show k / 2 ^ (d * n) = q from rfl,
          show (⟨(k + 1) % 2 ^ (d * n), Nat.mod_lt _ hN_pos⟩ : Fin (2 ^ (d * n))) =
            ⟨r + 1, hr_succ⟩ from Fin.ext hmod_succ,
          show (⟨k % 2 ^ (d * n), Nat.mod_lt _ hN_pos⟩ : Fin (2 ^ (d * n))) =
            ⟨r, hr_lt⟩ from rfl]
        push_cast
        ring_nf
      simp_rw [hdiff]
      rw [sum_abs_hilbertChildFrameEquiv]
      exact ih hr_succ
    · have hr_eq : r = N - 1 := by omega
      have hk1 : k + 1 = N * (q + 1) := by linarith [Nat.sub_add_cancel hN_pos]
      have hq1_lt : q + 1 < 2 ^ d := by
        have hmul : N * (q + 1) < 2 ^ d * N := by
          rw [← hk1, ← two_pow_mul_succ]
          exact hk
        nlinarith
      have hq_lt : q < 2 ^ d := lt_trans (Nat.lt_succ_self q) hq1_lt
      have hdiv_succ : (k + 1) / N = q + 1 := by
        rw [hk1, Nat.mul_div_right _ hN_pos]
      have hmod_succ : (k + 1) % N = 0 := by
        rw [hk1, Nat.mul_mod_right]
      set rAxis := padicValNat 2 (q + 1)
      have hstep : Nat.grayCode q ^^^ Nat.grayCode (q + 1) = 2 ^ rAxis :=
        Nat.grayCode_xor_grayCode_succ q
      have hrAxis_lt : rAxis < d := by
        have hxor_lt : Nat.grayCode q ^^^ Nat.grayCode (q + 1) < 2 ^ d :=
          Nat.xor_lt_two_pow (Nat.grayCode_lt_two_pow_iff.mpr hq_lt)
            (Nat.grayCode_lt_two_pow_iff.mpr hq1_lt)
        rw [hstep] at hxor_lt
        exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hxor_lt
      have hterm : ∀ j : Fin d,
          |((hilbertDiscrete d (n + 1) ⟨k + 1, hk⟩ j).val : ℤ) -
              ((hilbertDiscrete d (n + 1) ⟨k, lt_trans (Nat.lt_succ_self k) hk⟩ j).val : ℤ)| =
            if j = ⟨rAxis, hrAxis_lt⟩ then 1 else 0 := by
        intro j
        rw [hilbertDiscrete_succ_apply, hilbertDiscrete_succ_apply]
        have hk_mod_fin :
            (⟨k % 2 ^ (d * n), Nat.mod_lt _ hN_pos⟩ : Fin (2 ^ (d * n))) =
              ⟨2 ^ (d * n) - 1, Nat.sub_lt hN_pos Nat.one_pos⟩ := Fin.ext hr_eq
        have hk1_mod_fin :
            (⟨(k + 1) % 2 ^ (d * n), Nat.mod_lt _ hN_pos⟩ : Fin (2 ^ (d * n))) = 0 :=
          Fin.ext hmod_succ
        simp only [show (k + 1) / 2 ^ (d * n) = q + 1 from hdiv_succ,
          show k / 2 ^ (d * n) = q from rfl, hk_mod_fin, hk1_mod_fin, hilbertDiscrete_zero,
          val_hilbertChildFrameEquiv_zero]
        rw [val_hilbertChildFrameEquiv_exit hd hq_lt _ (fun i ↦ hilbertDiscrete_last hd i) j]
        by_cases hj : j = ⟨rAxis, hrAxis_lt⟩
        · subst hj
          simp only [↓reduceIte]
          rw [Nat.testBit_grayCode_succ_at_step hstep, Nat.testBit_hilbertEntry_succ_at_step hstep,
            Nat.testBit_hilbertExit_at_step hq1_lt hstep]
          cases (Nat.grayCode q).testBit rAxis <;> simp
        · have hne : j.val ≠ rAxis := fun h ↦ hj (Fin.ext h)
          simp only [hj, ↓reduceIte]
          rw [← Nat.testBit_grayCode_eq_succ_of_ne hstep hne,
            Nat.testBit_hilbertExit_eq_testBit_hilbertEntry_succ_of_ne hq1_lt hstep hne, sub_self,
            abs_zero]
      simp [hterm]

end PaperLib.HilbertCurve
