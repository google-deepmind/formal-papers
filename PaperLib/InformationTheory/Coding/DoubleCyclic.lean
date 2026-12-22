module

public import PaperLib.InformationTheory.Coding.CyclicCode

import Mathlib.Algebra.Field.ZMod

/-!
# Double Cyclic Codes, Polynomial-Pair Quotients, Generator Pairs, and Reversibility

Algebraic theory of double linear and double cyclic codes of block lengths `(m, n)` built on
`TauCeti.LinearCode`, `TauCeti.cyclicShiftEquiv`, and `TauCeti.codewordToPoly`:
1. Double linear codes `CodingTheory.DoubleLinearCode`, concatenation
   `CodingTheory.doubleSumEquiv`, simultaneous shifts `CodingTheory.doubleCyclicShiftEquiv`,
   `CodingTheory.doubleCyclicShift`, `CodingTheory.doubleShiftInt`,
   `CodingTheory.IsDoubleCyclicCode`, projections `CodingTheory.doubleFstCode` /
   `CodingTheory.doubleSndCode`, and `CodingTheory.IsSeparableDoubleCode`.
2. Polynomial-pair `R[X]`-module `CodingTheory.DoublePolyQuot`, shift-equivariant `R`-linear
   isomorphism `CodingTheory.doubleCodewordPolyEquiv`, and generator-pair codes
   `CodingTheory.doubleCyclicCodeOfPolys`.
3. Canonical generator-pair structure `CodingTheory.exists_generators_of_isDoubleCyclicCode`,
   explicit `F`-basis `CodingTheory.doubleGenSetFst` / `CodingTheory.doubleGenSetSnd`, minimal
   generating set `CodingTheory.span_lt_of_ssubset_doubleGenSet`, dimension
   `CodingTheory.finrank_doubleCyclicCodeOfPolys`, and cardinality
   `CodingTheory.natCard_doubleCyclicCodeOfPolys`.
4. Reversal `CodingTheory.wordReverse`, `CodingTheory.doubleReverse`,
   `CodingTheory.reverseDoubleCode`, `CodingTheory.IsReversibleDoubleCode`,
   `CodingTheory.IsDoubleCyclicCode.reverseDoubleCode`, and the characteristic-two criterion
   `CodingTheory.isReversibleDoubleCode_doubleCyclicCodeOfPolys_iff`.

## Main declarations

* `CodingTheory.DoubleLinearCode`, `CodingTheory.doubleSumEquiv`,
  `CodingTheory.doubleCyclicShiftEquiv`, `CodingTheory.doubleCyclicShift`,
  `CodingTheory.doubleShiftInt`, `CodingTheory.IsDoubleCyclicCode`, `CodingTheory.doubleFstCode`,
  `CodingTheory.doubleSndCode`, `CodingTheory.IsSeparableDoubleCode`.
* `CodingTheory.DoublePolyQuot`, `CodingTheory.mkDoublePolyQuot`, `CodingTheory.codewordPolyEquiv`,
  `CodingTheory.doubleCodewordPolyEquiv`, `CodingTheory.doubleCyclicCodeOfPolys`,
  `CodingTheory.isDoubleCyclicCode_doubleCyclicCodeOfPolys`,
  `CodingTheory.mem_doubleCyclicCodeOfPolys_iff`.
* `CodingTheory.exists_generators_of_isDoubleCyclicCode`, `CodingTheory.doubleGenSetFst`,
  `CodingTheory.doubleGenSetSnd`, `CodingTheory.card_doubleGenSetFst`,
  `CodingTheory.card_doubleGenSetSnd`, `CodingTheory.disjoint_doubleGenSetFst_doubleGenSetSnd`,
  `CodingTheory.span_doubleGenSet`, `CodingTheory.linearIndependent_doubleGenSet`,
  `CodingTheory.span_lt_of_ssubset_doubleGenSet`, `CodingTheory.finrank_doubleCyclicCodeOfPolys`,
  `CodingTheory.natCard_doubleCyclicCodeOfPolys`.
* `CodingTheory.wordReverse`, `CodingTheory.doubleReverse`, `CodingTheory.reverseDoubleCode`,
  `CodingTheory.IsReversibleDoubleCode`, `CodingTheory.IsDoubleCyclicCode.reverseDoubleCode`,
  `CodingTheory.isReversibleDoubleCode_doubleCyclicCodeOfPolys_iff`.
* `CodingTheory.isReversibleDoubleCode_example_zmod_two_four_two`,
  `CodingTheory.not_isReversibleDoubleCode_example_zmod_two_three_three`.

## References

* Divya Acharya, Prasanna Poojary, Vadiraja Bhatta G. R, *Reversible and Reversible-Complement
  Double Cyclic Codes over F4+vF4 and its Application to DNA Codes*, arXiv:2512.13295 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Polynomial TauCeti

namespace CodingTheory

/-! ### Carriers, simultaneous cyclic shifts, projections, and separability -/

section ShiftsExplicit

/-- A **double linear code** of block lengths `(m, n)` over a semiring `R` is an `R`-submodule of
`(Fin m → R) × (Fin n → R)`. -/
abbrev DoubleLinearCode (R : Type*) [Semiring R] (m n : ℕ) :=
  Submodule R ((Fin m → R) × (Fin n → R))

/-- The canonical `R`-linear equivalence concatenating `(Fin m → R) × (Fin n → R)` into
`Fin m ⊕ Fin n → R`. -/
def doubleSumEquiv (R : Type*) [Semiring R] (m n : ℕ) :
    ((Fin m → R) × (Fin n → R)) ≃ₗ[R] (Fin m ⊕ Fin n → R) where
  toFun w := Sum.elim w.1 w.2
  invFun f := (fun i ↦ f (Sum.inl i), fun j ↦ f (Sum.inr j))
  left_inv _ := Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)
  right_inv _ := funext fun x ↦ by cases x <;> rfl
  map_add' _ _ := funext fun x ↦ by cases x <;> rfl
  map_smul' _ _ := funext fun x ↦ by cases x <;> rfl

/-- Defining equation for `doubleSumEquiv`. -/
theorem doubleSumEquiv_def (R : Type*) [Semiring R] (m n : ℕ) :
    doubleSumEquiv R m n =
      { toFun := fun w ↦ Sum.elim w.1 w.2
        invFun := fun f ↦ (fun i ↦ f (Sum.inl i), fun j ↦ f (Sum.inr j))
        left_inv := (doubleSumEquiv R m n).left_inv
        right_inv := (doubleSumEquiv R m n).right_inv
        map_add' := (doubleSumEquiv R m n).map_add'
        map_smul' := (doubleSumEquiv R m n).map_smul' } := (rfl)

/-- The simultaneous right cyclic-shift linear equivalence on `(Fin m → R) × (Fin n → R)`. -/
def doubleCyclicShiftEquiv (R : Type*) [Semiring R] (m n : ℕ) :
    ((Fin m → R) × (Fin n → R)) ≃ₗ[R] ((Fin m → R) × (Fin n → R)) :=
  (cyclicShiftEquiv R m).prodCongr (cyclicShiftEquiv R n)

/-- Defining equation for `doubleCyclicShiftEquiv`. -/
theorem doubleCyclicShiftEquiv_def (R : Type*) [Semiring R] (m n : ℕ) :
    doubleCyclicShiftEquiv R m n = (cyclicShiftEquiv R m).prodCongr (cyclicShiftEquiv R n) := (rfl)

/-- The simultaneous right cyclic-shift linear endomorphism on `(Fin m → R) × (Fin n → R)`. -/
def doubleCyclicShift (R : Type*) [Semiring R] (m n : ℕ) :
    ((Fin m → R) × (Fin n → R)) →ₗ[R] ((Fin m → R) × (Fin n → R)) :=
  (doubleCyclicShiftEquiv R m n).toLinearMap

/-- Defining equation for `doubleCyclicShift`. -/
theorem doubleCyclicShift_def (R : Type*) [Semiring R] (m n : ℕ) :
    doubleCyclicShift R m n = (doubleCyclicShiftEquiv R m n).toLinearMap := (rfl)

/-- The `i`-th simultaneous cyclic shift (`i : ℤ`) on `(Fin m → R) × (Fin n → R)`. -/
def doubleShiftInt (R : Type*) [Semiring R] (m n : ℕ) (i : ℤ) :
    ((Fin m → R) × (Fin n → R)) ≃ₗ[R] ((Fin m → R) × (Fin n → R)) :=
  (doubleCyclicShiftEquiv R m n) ^ i

/-- Defining equation for `doubleShiftInt`. -/
theorem doubleShiftInt_def (R : Type*) [Semiring R] (m n : ℕ) (i : ℤ) :
    doubleShiftInt R m n i = (doubleCyclicShiftEquiv R m n) ^ i := (rfl)

@[simp]
theorem doubleShiftInt_zero (R : Type*) [Semiring R] (m n : ℕ) :
    doubleShiftInt R m n 0 = 1 := zpow_zero _

@[simp]
theorem doubleShiftInt_natCast (R : Type*) [Semiring R] (m n k : ℕ) :
    doubleShiftInt R m n (k : ℤ) = (doubleCyclicShiftEquiv R m n) ^ k := zpow_natCast _ k

end ShiftsExplicit

section DoubleCyclicSemiring

variable {R : Type*} [Semiring R]

@[simp, grind =]
theorem doubleSumEquiv_apply (m n : ℕ) (w : (Fin m → R) × (Fin n → R)) :
    doubleSumEquiv R m n w = Sum.elim w.1 w.2 := (rfl)

@[simp, grind =]
theorem doubleSumEquiv_symm_apply (m n : ℕ) (f : Fin m ⊕ Fin n → R) :
    (doubleSumEquiv R m n).symm f = (fun i ↦ f (Sum.inl i), fun j ↦ f (Sum.inr j)) := (rfl)

@[simp, grind =]
theorem doubleCyclicShiftEquiv_apply (m n : ℕ) (w : (Fin m → R) × (Fin n → R)) :
    doubleCyclicShiftEquiv R m n w = (cyclicShiftEquiv R m w.1, cyclicShiftEquiv R n w.2) := (rfl)

@[simp, grind =]
theorem doubleCyclicShiftEquiv_symm_apply (m n : ℕ) (w : (Fin m → R) × (Fin n → R)) :
    (doubleCyclicShiftEquiv R m n).symm w =
      ((cyclicShiftEquiv R m).symm w.1, (cyclicShiftEquiv R n).symm w.2) := (rfl)

@[simp, grind =]
theorem doubleCyclicShift_apply (m n : ℕ) (w : (Fin m → R) × (Fin n → R)) :
    doubleCyclicShift R m n w = (cyclicShift R m w.1, cyclicShift R n w.2) := (rfl)

private lemma doubleCyclicShiftEquiv_pow_apply (m n k : ℕ) (w : (Fin m → R) × (Fin n → R)) :
    ((doubleCyclicShiftEquiv R m n) ^ k) w =
      (((cyclicShiftEquiv R m) ^ k) w.1, ((cyclicShiftEquiv R n) ^ k) w.2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, doubleCyclicShiftEquiv_apply, ih, pow_succ', pow_succ',
      mul_apply_eq_comp, mul_apply_eq_comp]

variable (R) in
/-- Raising `doubleCyclicShiftEquiv R m n` to `Nat.lcm m n` yields the identity equivalence. -/
@[simp]
theorem doubleCyclicShiftEquiv_pow_lcm (m n : ℕ) :
    (doubleCyclicShiftEquiv R m n) ^ (Nat.lcm m n) = 1 := by
  ext w : 1; rw [doubleCyclicShiftEquiv_pow_apply]; refine Prod.ext ?_ ?_ <;> dsimp only
  · obtain ⟨q₁, hq₁⟩ := Nat.dvd_lcm_left m n
    rw [hq₁, pow_mul, cyclicShiftEquiv_pow_self, one_pow]; rfl
  · obtain ⟨q₂, hq₂⟩ := Nat.dvd_lcm_right m n
    rw [hq₂, pow_mul, cyclicShiftEquiv_pow_self, one_pow]; rfl

private lemma cyclicShiftEquiv_zpow_apply {s : ℕ} [NeZero s] (i : ℤ) (v : Fin s → R) (j : Fin s) :
    (((cyclicShiftEquiv R s) ^ i) v) j = v ⟨((((j : ℕ) : ℤ) - i) % (s : ℤ)).toNat, by
      have hs : (0 : ℤ) < s := Nat.cast_pos.mpr (NeZero.pos s)
      have := Int.emod_lt_of_pos (((j : ℕ) : ℤ) - i) hs
      have := Int.emod_nonneg (((j : ℕ) : ℤ) - i) hs.ne'; omega⟩ := by
  have hs_pos : 0 < s := NeZero.pos s
  induction i using Int.induction_on generalizing j with
  | zero =>
    rw [zpow_zero]; change v j = _; congr 1; refine Fin.ext ?_
    simp [Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr j.isLt)]
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, mul_apply_eq_comp, cyclicShiftEquiv_apply, ih]
    congr 1; refine Fin.ext ?_; dsimp only
    by_cases hj0 : (j : ℕ) = 0
    · rw [show ((cyclicShiftPerm s).symm j : ℕ) = s - 1 by
          rw [cyclicShiftPerm_symm_apply_val, hj0, zero_add, Nat.mod_eq_of_lt (by omega)],
        hj0, Nat.cast_sub hs_pos, Nat.cast_one, Nat.cast_zero,
        show (s : ℤ) - 1 - (k : ℤ) = (0 - (1 + (k : ℤ))) + (s : ℤ) by ring, Int.add_emod_right]
    · have := j.isLt
      rw [show ((cyclicShiftPerm s).symm j : ℕ) = (j : ℕ) - 1 by
          rw [cyclicShiftPerm_symm_apply_val, show (j : ℕ) + (s - 1) = ((j : ℕ) - 1) + s by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
        Nat.cast_sub (by omega : 1 ≤ (j : ℕ)), Nat.cast_one,
        show ((j : ℕ) : ℤ) - 1 - k = j - (1 + k) by ring]
  | pred k ih =>
    rw [show -(k : ℤ) - 1 = -1 + -(k : ℤ) by ring, zpow_add, zpow_neg_one, mul_apply_eq_comp]
    change (((cyclicShiftEquiv R s) ^ (-(k : ℤ))) v) (cyclicShiftPerm s j) = _
    rw [ih]; congr 1; refine Fin.ext ?_; dsimp only
    by_cases hjs : (j : ℕ) + 1 < s
    · rw [show (cyclicShiftPerm s j : ℕ) = (j : ℕ) + 1 by
          rw [cyclicShiftPerm_apply_val, Nat.mod_eq_of_lt hjs],
        Nat.cast_add, Nat.cast_one, show ((j : ℕ) : ℤ) + 1 - -(k : ℤ) = j - (-1 + -k) by ring]
    · have hj_eq : (j : ℕ) + 1 = s := by have := j.isLt; omega
      rw [show (cyclicShiftPerm s j : ℕ) = 0 by
          rw [cyclicShiftPerm_apply_val, hj_eq, Nat.mod_self],
        Nat.cast_zero, show ((j : ℕ) : ℤ) = (s : ℤ) - 1 by omega,
        show (0 : ℤ) - -(k : ℤ) = ((s - 1) - (-1 + -(k : ℤ))) - (s : ℤ) by ring,
        Int.sub_emod_right]

private lemma doubleShiftInt_apply_prod (m n : ℕ) (i : ℤ) (w : (Fin m → R) × (Fin n → R)) :
    doubleShiftInt R m n i w =
      (((cyclicShiftEquiv R m) ^ i) w.1, ((cyclicShiftEquiv R n) ^ i) w.2) := by
  rw [doubleShiftInt_def]; induction i using Int.induction_on with
  | zero => rfl
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, mul_apply_eq_comp, doubleCyclicShiftEquiv_apply,
      ih, zpow_add, zpow_one, zpow_add, zpow_one, mul_apply_eq_comp, mul_apply_eq_comp]
  | pred k ih =>
    rw [show -(k : ℤ) - 1 = -1 + -(k : ℤ) by ring, zpow_add, zpow_neg_one, mul_apply_eq_comp]
    change (doubleCyclicShiftEquiv R m n).symm (((doubleCyclicShiftEquiv R m n) ^ (-(k : ℤ))) w) = _
    rw [doubleCyclicShiftEquiv_symm_apply, ih, zpow_add, zpow_neg_one, zpow_add, zpow_neg_one,
      mul_apply_eq_comp, mul_apply_eq_comp]; rfl

/-- Coordinate modulo formula for the first block of `doubleShiftInt R m n i w` (`m ≠ 0`). -/
theorem doubleShiftInt_fst_apply {m n : ℕ} [NeZero m] (i : ℤ) (w : (Fin m → R) × (Fin n → R))
    (j : Fin m) : (doubleShiftInt R m n i w).1 j = w.1 ⟨((((j : ℕ) : ℤ) - i) % (m : ℤ)).toNat, by
      have hm : (0 : ℤ) < m := Nat.cast_pos.mpr (NeZero.pos m)
      have := Int.emod_lt_of_pos (((j : ℕ) : ℤ) - i) hm
      have := Int.emod_nonneg (((j : ℕ) : ℤ) - i) hm.ne'; omega⟩ := by
  rw [doubleShiftInt_apply_prod]; dsimp only; rw [cyclicShiftEquiv_zpow_apply]

/-- Coordinate modulo formula for the second block of `doubleShiftInt R m n i w` (`n ≠ 0`). -/
theorem doubleShiftInt_snd_apply {m n : ℕ} [NeZero n] (i : ℤ) (w : (Fin m → R) × (Fin n → R))
    (k : Fin n) : (doubleShiftInt R m n i w).2 k = w.2 ⟨((((k : ℕ) : ℤ) - i) % (n : ℤ)).toNat, by
      have hn : (0 : ℤ) < n := Nat.cast_pos.mpr (NeZero.pos n)
      have := Int.emod_lt_of_pos (((k : ℕ) : ℤ) - i) hn
      have := Int.emod_nonneg (((k : ℕ) : ℤ) - i) hn.ne'; omega⟩ := by
  rw [doubleShiftInt_apply_prod]; dsimp only; rw [cyclicShiftEquiv_zpow_apply]

/-- A double linear code `C : DoubleLinearCode R m n` is **double cyclic** if it is closed under
the simultaneous cyclic shift `doubleCyclicShift R m n`. -/
def IsDoubleCyclicCode {m n : ℕ} (C : DoubleLinearCode R m n) : Prop :=
  ∀ w ∈ C, doubleCyclicShift R m n w ∈ C

@[simp, grind =]
theorem isDoubleCyclicCode_iff {m n : ℕ} {C : DoubleLinearCode R m n} :
    IsDoubleCyclicCode C ↔ ∀ w ∈ C, doubleCyclicShift R m n w ∈ C := Iff.rfl

/-- `C` is double cyclic if and only if `C.map (doubleCyclicShift R m n) ≤ C`. -/
theorem isDoubleCyclicCode_iff_map_le {m n : ℕ} {C : DoubleLinearCode R m n} :
    IsDoubleCyclicCode C ↔ C.map (doubleCyclicShift R m n) ≤ C := by
  rw [isDoubleCyclicCode_iff, Submodule.map_le_iff_le_comap]; rfl

private lemma exists_pos_pow_doubleCyclicShiftEquiv_eq_one (m n : ℕ) :
    ∃ N : ℕ, 0 < N ∧ (doubleCyclicShiftEquiv R m n) ^ N = 1 := by
  refine ⟨Nat.lcm (max m 1) (max n 1),
    Nat.lcm_pos (Nat.le_max_right m 1) (Nat.le_max_right n 1), ?_⟩
  ext w : 1; rw [doubleCyclicShiftEquiv_pow_apply]; refine Prod.ext ?_ ?_ <;> dsimp only
  · cases m with
    | zero => ext i; exact Fin.elim0 i
    | succ k =>
      obtain ⟨q, hq⟩ := Nat.dvd_lcm_left (max (k + 1) 1) (max n 1)
      rw [hq, max_eq_left (Nat.succ_pos k), pow_mul, cyclicShiftEquiv_pow_self, one_pow]; rfl
  · cases n with
    | zero => ext i; exact Fin.elim0 i
    | succ l =>
      obtain ⟨q, hq⟩ := Nat.dvd_lcm_right (max m 1) (max (l + 1) 1)
      rw [hq, max_eq_left (Nat.succ_pos l), pow_mul, cyclicShiftEquiv_pow_self, one_pow]; rfl

/-- Over any semiring `R`, `C` is double cyclic if and only if
`C.map (doubleCyclicShift R m n) = C`. -/
theorem isDoubleCyclicCode_iff_map_eq {m n : ℕ} {C : DoubleLinearCode R m n} :
    IsDoubleCyclicCode C ↔ C.map (doubleCyclicShift R m n) = C := by
  refine ⟨fun hC ↦ le_antisymm (isDoubleCyclicCode_iff_map_le.mp hC) fun w hw ↦ ?_,
    fun h ↦ isDoubleCyclicCode_iff_map_le.mpr h.le⟩
  have hpow : ∀ k : ℕ, ((doubleCyclicShiftEquiv R m n) ^ k) w ∈ C := fun k ↦ by
    induction k with
    | zero => simpa using hw
    | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact hC _ ih
  obtain ⟨N, hNpos, hN⟩ := exists_pos_pow_doubleCyclicShiftEquiv_eq_one (R := R) m n
  refine ⟨((doubleCyclicShiftEquiv R m n) ^ (N - 1)) w, hpow (N - 1), ?_⟩
  change doubleCyclicShiftEquiv R m n (((doubleCyclicShiftEquiv R m n) ^ (N - 1)) w) = w
  rw [← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel hNpos, hN]; rfl

/-- Any double cyclic code is closed under `doubleShiftInt R m n i` for every integer `i : ℤ`. -/
theorem IsDoubleCyclicCode.doubleShiftInt_mem {m n : ℕ} {C : DoubleLinearCode R m n}
    (hC : IsDoubleCyclicCode C) (i : ℤ) {w : (Fin m → R) × (Fin n → R)} (hw : w ∈ C) :
    doubleShiftInt R m n i w ∈ C := by
  have hsymm : ∀ u ∈ C, (doubleCyclicShiftEquiv R m n).symm u ∈ C := fun u hu ↦ by
    rw [← isDoubleCyclicCode_iff_map_eq.mp hC] at hu
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hu
    simpa [doubleCyclicShift_def] using hv
  rw [doubleShiftInt_def]
  induction i using Int.induction_on with
  | zero => simpa using hw
  | succ k ih => rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, mul_apply_eq_comp]; exact hC _ ih
  | pred k ih =>
    rw [show -(k : ℤ) - 1 = -1 + -(k : ℤ) by ring, zpow_add, zpow_neg_one, mul_apply_eq_comp]
    exact hsymm _ ih

/-- Canonical projection of a double linear code onto its first `m` coordinates. -/
def doubleFstCode {m n : ℕ} (C : DoubleLinearCode R m n) : LinearCode R (Fin m) :=
  C.map (LinearMap.fst R (Fin m → R) (Fin n → R))

/-- Defining equation for `doubleFstCode`. -/
theorem doubleFstCode_def {m n : ℕ} (C : DoubleLinearCode R m n) :
    doubleFstCode C = C.map (LinearMap.fst R (Fin m → R) (Fin n → R)) := (rfl)

@[simp, grind =]
theorem mem_doubleFstCode_iff {m n : ℕ} {C : DoubleLinearCode R m n} {u : Fin m → R} :
    u ∈ doubleFstCode C ↔ ∃ v : Fin n → R, (u, v) ∈ C := by
  rw [doubleFstCode_def, Submodule.mem_map]
  exact ⟨fun ⟨w, hw, heq⟩ ↦ ⟨w.2, heq ▸ hw⟩, fun ⟨v, hv⟩ ↦ ⟨(u, v), hv, rfl⟩⟩

/-- Canonical projection of a double linear code onto its last `n` coordinates. -/
def doubleSndCode {m n : ℕ} (C : DoubleLinearCode R m n) : LinearCode R (Fin n) :=
  C.map (LinearMap.snd R (Fin m → R) (Fin n → R))

/-- Defining equation for `doubleSndCode`. -/
theorem doubleSndCode_def {m n : ℕ} (C : DoubleLinearCode R m n) :
    doubleSndCode C = C.map (LinearMap.snd R (Fin m → R) (Fin n → R)) := (rfl)

@[simp, grind =]
theorem mem_doubleSndCode_iff {m n : ℕ} {C : DoubleLinearCode R m n} {v : Fin n → R} :
    v ∈ doubleSndCode C ↔ ∃ u : Fin m → R, (u, v) ∈ C := by
  rw [doubleSndCode_def, Submodule.mem_map]
  exact ⟨fun ⟨w, hw, heq⟩ ↦ ⟨w.1, heq ▸ hw⟩, fun ⟨u, hu⟩ ↦ ⟨(u, v), hu, rfl⟩⟩

/-- The first coordinate projection of a double cyclic code is a cyclic code of length `m`. -/
theorem IsDoubleCyclicCode.isCyclicCode_doubleFstCode {m n : ℕ} {C : DoubleLinearCode R m n}
    (hC : IsDoubleCyclicCode C) : IsCyclicCode (doubleFstCode C) := by
  rw [isCyclicCode_iff]; intro u hu; obtain ⟨v, hv⟩ := mem_doubleFstCode_iff.mp hu
  exact mem_doubleFstCode_iff.mpr ⟨cyclicShift R n v, hC (u, v) hv⟩

/-- The second coordinate projection of a double cyclic code is a cyclic code of length `n`. -/
theorem IsDoubleCyclicCode.isCyclicCode_doubleSndCode {m n : ℕ} {C : DoubleLinearCode R m n}
    (hC : IsDoubleCyclicCode C) : IsCyclicCode (doubleSndCode C) := by
  rw [isCyclicCode_iff]; intro v hv; obtain ⟨u, hu⟩ := mem_doubleSndCode_iff.mp hv
  exact mem_doubleSndCode_iff.mpr ⟨cyclicShift R m u, hC (u, v) hu⟩

/-- A double linear code `C` is **separable** if it equals the direct product of its coordinate
projections `doubleFstCode C` and `doubleSndCode C`. -/
def IsSeparableDoubleCode {m n : ℕ} (C : DoubleLinearCode R m n) : Prop :=
  C = (doubleFstCode C).prod (doubleSndCode C)

@[simp, grind =]
theorem isSeparableDoubleCode_iff {m n : ℕ} {C : DoubleLinearCode R m n} :
    IsSeparableDoubleCode C ↔ C = (doubleFstCode C).prod (doubleSndCode C) := Iff.rfl

@[simp]
theorem doubleFstCode_prod {m n : ℕ} (C₁ : LinearCode R (Fin m)) (C₂ : LinearCode R (Fin n)) :
    doubleFstCode (C₁.prod C₂) = C₁ := by
  ext u; simp only [mem_doubleFstCode_iff, Submodule.mem_prod, exists_and_left,
    and_iff_left_iff_imp]; exact fun _ ↦ ⟨0, C₂.zero_mem⟩

@[simp]
theorem doubleSndCode_prod {m n : ℕ} (C₁ : LinearCode R (Fin m)) (C₂ : LinearCode R (Fin n)) :
    doubleSndCode (C₁.prod C₂) = C₂ := by
  ext v; simp only [mem_doubleSndCode_iff, Submodule.mem_prod, exists_and_right,
    and_iff_right_iff_imp]; exact fun _ ↦ ⟨0, C₁.zero_mem⟩

/-- Every direct-product code `C₁.prod C₂` is separable. -/
theorem isSeparableDoubleCode_prod {m n : ℕ} (C₁ : LinearCode R (Fin m))
    (C₂ : LinearCode R (Fin n)) : IsSeparableDoubleCode (C₁.prod C₂) := by
  rw [isSeparableDoubleCode_iff, doubleFstCode_prod, doubleSndCode_prod]

/-- A direct-product double code `C₁.prod C₂` is double cyclic if and only if both `C₁` and `C₂`
are cyclic codes. -/
theorem isDoubleCyclicCode_prod_iff {m n : ℕ} {C₁ : LinearCode R (Fin m)}
    {C₂ : LinearCode R (Fin n)} :
    IsDoubleCyclicCode (C₁.prod C₂) ↔ IsCyclicCode C₁ ∧ IsCyclicCode C₂ :=
  ⟨fun h ↦ ⟨doubleFstCode_prod C₁ C₂ ▸ h.isCyclicCode_doubleFstCode,
      doubleSndCode_prod C₁ C₂ ▸ h.isCyclicCode_doubleSndCode⟩,
    fun ⟨h₁, h₂⟩ ⟨u, v⟩ ⟨hu, hv⟩ ↦ ⟨h₁ u hu, h₂ v hv⟩⟩

end DoubleCyclicSemiring

/-! ### Polynomial-pair quotient module `DoublePolyQuot` and generator-pair codes -/

noncomputable section DoublePolyQuot

/-- The polynomial-pair quotient `R[X]`-module
`(R[X] ⧸ ⟨X ^ m - 1⟩) × (R[X] ⧸ ⟨X ^ n - 1⟩)`. -/
abbrev DoublePolyQuot (R : Type*) [CommRing R] (m n : ℕ) :=
  (R[X] ⧸ Ideal.span ({X ^ m - 1} : Set R[X])) × (R[X] ⧸ Ideal.span ({X ^ n - 1} : Set R[X]))

/-- Canonical pair constructor sending `(p, q) ∈ R[X] × R[X]` to its coset pair in
`DoublePolyQuot R m n`. -/
def mkDoublePolyQuot {R : Type*} [CommRing R] (m n : ℕ) (p q : R[X]) : DoublePolyQuot R m n :=
  (Ideal.Quotient.mk _ p, Ideal.Quotient.mk _ q)

/-- Defining equation for `mkDoublePolyQuot`. -/
theorem mkDoublePolyQuot_def {R : Type*} [CommRing R] (m n : ℕ) (p q : R[X]) :
    mkDoublePolyQuot m n p q = (Ideal.Quotient.mk _ p, Ideal.Quotient.mk _ q) := (rfl)

@[simp]
theorem mkDoublePolyQuot_zero (R : Type*) [CommRing R] (m n : ℕ) :
    mkDoublePolyQuot (R := R) m n 0 0 = 0 := by simp [mkDoublePolyQuot]

private lemma mkDoublePolyQuot_add {R : Type*} [CommRing R] (m n : ℕ) (p₁ q₁ p₂ q₂ : R[X]) :
    mkDoublePolyQuot m n (p₁ + p₂) (q₁ + q₂) =
      mkDoublePolyQuot m n p₁ q₁ + mkDoublePolyQuot m n p₂ q₂ := by simp [mkDoublePolyQuot]

private lemma mkDoublePolyQuot_sub {R : Type*} [CommRing R] (m n : ℕ) (p₁ q₁ p₂ q₂ : R[X]) :
    mkDoublePolyQuot m n (p₁ - p₂) (q₁ - q₂) =
      mkDoublePolyQuot m n p₁ q₁ - mkDoublePolyQuot m n p₂ q₂ := by simp [mkDoublePolyQuot]

@[simp]
theorem smul_mkDoublePolyQuot {R : Type*} [CommRing R] (m n : ℕ) (r p q : R[X]) :
    r • mkDoublePolyQuot m n p q = mkDoublePolyQuot m n (r * p) (r * q) := (rfl)

/-- Equality criterion in `DoublePolyQuot R m n` modulo `X ^ m - 1` and `X ^ n - 1`. -/
theorem mkDoublePolyQuot_eq_iff {R : Type*} [CommRing R] {m n : ℕ} {p₁ q₁ p₂ q₂ : R[X]} :
    mkDoublePolyQuot m n p₁ q₁ = mkDoublePolyQuot m n p₂ q₂ ↔
      (X ^ m - 1 : R[X]) ∣ p₁ - p₂ ∧ (X ^ n - 1 : R[X]) ∣ q₁ - q₂ := by
  simp only [mkDoublePolyQuot_def, Prod.mk.injEq, Ideal.Quotient.eq, Ideal.mem_span_singleton]

/-- The `R`-linear isomorphism between `Fin n → R` and `R[X] ⧸ Ideal.span {X ^ n - 1}` (`n ≠ 0`)
sending `v` to `Ideal.Quotient.mk _ (codewordToPoly v)` and inverting via `modByMonic` (`%ₘ`) by
`X ^ n - 1`. -/
def codewordPolyEquiv (R : Type*) [CommRing R] (n : ℕ) [NeZero n] :
    (Fin n → R) ≃ₗ[R] (R[X] ⧸ Ideal.span ({X ^ n - 1} : Set R[X])) :=
  let I : Ideal R[X] := Ideal.span ({X ^ n - 1} : Set R[X])
  let fwd : (Fin n → R) →ₗ[R] (R[X] ⧸ I) :=
    (Ideal.Quotient.mkₐ R I).toLinearMap.comp (codewordToPoly (R := R) (n := n))
  let toWord : R[X] →ₗ[R] (Fin n → R) :=
    (polyToCodeword (R := R) n).comp (Polynomial.modByMonicHom (X ^ n - 1))
  have hmon : (X ^ n - 1 : R[X]).Monic := by
    simpa only [C_1] using monic_X_pow_sub_C (1 : R) (NeZero.ne n)
  have hker : I.restrictScalars R ≤ LinearMap.ker toWord := fun p hp ↦ by
    rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton] at hp
    rw [LinearMap.mem_ker]; change polyToCodeword n (p %ₘ (X ^ n - 1)) = 0
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hmon).mpr hp, map_zero]
  { toFun := fwd
    invFun := Submodule.liftQ (I.restrictScalars R) toWord hker
    map_add' := fwd.map_add
    map_smul' := fwd.map_smul
    left_inv := fun v ↦ by
      ext i; change polyToCodeword n (codewordToPoly v %ₘ (X ^ n - 1)) i = v i
      rcases subsingleton_or_nontrivial R with hR | hR
      · exact Subsingleton.elim _ _
      · have hdeg : (X ^ n - 1 : R[X]).degree = (n : WithBot ℕ) := by
          simpa only [C_1] using degree_X_pow_sub_C (NeZero.pos n) (1 : R)
        rw [(Polynomial.modByMonic_eq_self_iff hmon).mpr (hdeg.symm ▸ degree_codewordToPoly_lt v),
          polyToCodeword_codewordToPoly]
    right_inv := fun x ↦ Submodule.Quotient.induction_on (I.restrictScalars R) x fun p ↦ by
      change Ideal.Quotient.mk I (codewordToPoly (polyToCodeword n (p %ₘ (X ^ n - 1)))) =
        Ideal.Quotient.mk I p
      rcases subsingleton_or_nontrivial R with hR | hR
      · exact Subsingleton.elim _ _
      · have hdeg : (X ^ n - 1 : R[X]).degree = (n : WithBot ℕ) := by
          simpa only [C_1] using degree_X_pow_sub_C (NeZero.pos n) (1 : R)
        rw [codewordToPoly_polyToCodeword_of_degree_lt
            (hdeg ▸ Polynomial.degree_modByMonic_lt p hmon),
          Ideal.Quotient.eq, Ideal.mem_span_singleton]
        have hdiv := Polynomial.modByMonic_add_div p (X ^ n - 1)
        exact ⟨-(p /ₘ (X ^ n - 1)), by
          calc p %ₘ (X ^ n - 1) - p
              = (p %ₘ (X ^ n - 1) + (X ^ n - 1) * (p /ₘ (X ^ n - 1))) - p -
                  (X ^ n - 1) * (p /ₘ (X ^ n - 1)) := by ring
            _ = (X ^ n - 1) * -(p /ₘ (X ^ n - 1)) := by rw [hdiv]; ring⟩ }

/-- The `R`-linear isomorphism between `(Fin m → R) × (Fin n → R)` and `DoublePolyQuot R m n`
sending `(u, v)` to `mkDoublePolyQuot m n (codewordToPoly u) (codewordToPoly v)`, with inverse
given by `modByMonic` (`%ₘ`) modulo `X ^ m - 1` and `X ^ n - 1`. -/
def doubleCodewordPolyEquiv (R : Type*) [CommRing R] (m n : ℕ) [NeZero m] [NeZero n] :
    ((Fin m → R) × (Fin n → R)) ≃ₗ[R] DoublePolyQuot R m n :=
  (codewordPolyEquiv R m).prodCongr (codewordPolyEquiv R n)

/-- Defining equation for `doubleCodewordPolyEquiv`. -/
theorem doubleCodewordPolyEquiv_def (R : Type*) [CommRing R] (m n : ℕ) [NeZero m] [NeZero n] :
    doubleCodewordPolyEquiv R m n =
      (codewordPolyEquiv R m).prodCongr (codewordPolyEquiv R n) := (rfl)

variable {R : Type*} [CommRing R]

@[simp, grind =]
theorem codewordPolyEquiv_apply (n : ℕ) [NeZero n] (v : Fin n → R) :
    codewordPolyEquiv R n v = Ideal.Quotient.mk _ (codewordToPoly v) := (rfl)

@[simp, grind =]
theorem codewordPolyEquiv_symm_mk (n : ℕ) [NeZero n] (p : R[X]) :
    (codewordPolyEquiv R n).symm (Ideal.Quotient.mk _ p) =
      polyToCodeword n (p %ₘ (X ^ n - 1)) := (rfl)

@[simp, grind =]
theorem doubleCodewordPolyEquiv_apply (m n : ℕ) [NeZero m] [NeZero n]
    (w : (Fin m → R) × (Fin n → R)) :
    doubleCodewordPolyEquiv R m n w =
      mkDoublePolyQuot m n (codewordToPoly w.1) (codewordToPoly w.2) := (rfl)

@[simp, grind =]
theorem doubleCodewordPolyEquiv_symm_mkDoublePolyQuot (m n : ℕ) [NeZero m] [NeZero n]
    (p q : R[X]) :
    (doubleCodewordPolyEquiv R m n).symm (mkDoublePolyQuot m n p q) =
      (polyToCodeword m (p %ₘ (X ^ m - 1)), polyToCodeword n (q %ₘ (X ^ n - 1))) := (rfl)

variable (R) in
/-- Simultaneous cyclic shift on `R^m × R^n` corresponds under `doubleCodewordPolyEquiv` to
multiplication by `X` in `DoublePolyQuot R m n`. -/
theorem doubleCodewordPolyEquiv_doubleCyclicShift (m n : ℕ) [NeZero m] [NeZero n]
    (w : (Fin m → R) × (Fin n → R)) :
    doubleCodewordPolyEquiv R m n (doubleCyclicShift R m n w) =
      (X : R[X]) • doubleCodewordPolyEquiv R m n w := by
  rw [doubleCodewordPolyEquiv_apply, doubleCyclicShift_apply, doubleCodewordPolyEquiv_apply,
    smul_mkDoublePolyQuot, mkDoublePolyQuot_eq_iff, codewordToPoly_cyclicShift,
    codewordToPoly_cyclicShift]
  exact ⟨⟨-C (w.1 ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩), by ring⟩,
    ⟨-C (w.2 ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩), by ring⟩⟩

variable (R) in
/-- Iterated simultaneous cyclic shift by `i : ℕ` corresponds under `doubleCodewordPolyEquiv` to
scalar multiplication by `X ^ i` in `DoublePolyQuot R m n`. -/
theorem doubleCodewordPolyEquiv_pow_shift (m n : ℕ) [NeZero m] [NeZero n] (i : ℕ)
    (w : (Fin m → R) × (Fin n → R)) :
    doubleCodewordPolyEquiv R m n (((doubleCyclicShiftEquiv R m n) ^ i) w) =
      (X ^ i : R[X]) • doubleCodewordPolyEquiv R m n w := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change doubleCodewordPolyEquiv R m n
      (doubleCyclicShift R m n (((doubleCyclicShiftEquiv R m n) ^ i) w)) = _
    rw [doubleCodewordPolyEquiv_doubleCyclicShift, ih, ← mul_smul, pow_succ']

private lemma C_smul_eq_smul_doublePolyQuot {m n : ℕ} (c : R) (x : DoublePolyQuot R m n) :
    (C c : R[X]) • x = c • x := by
  obtain ⟨x₁, x₂⟩ := x
  refine Submodule.Quotient.induction_on _ x₁ fun p ↦
    Submodule.Quotient.induction_on _ x₂ fun q ↦ ?_
  change mkDoublePolyQuot m n (C c * p) (C c * q) = c • mkDoublePolyQuot m n p q
  rw [← Polynomial.smul_eq_C_mul, ← Polynomial.smul_eq_C_mul]; rfl

/-- Over a commutative ring (`m ≠ 0`, `n ≠ 0`), a double linear code `C` is double cyclic if and
only if its image in `DoublePolyQuot R m n` is closed under `(p : R[X]) • ·`. -/
theorem isDoubleCyclicCode_iff_smul_mem {m n : ℕ} [NeZero m] [NeZero n]
    {C : DoubleLinearCode R m n} :
    IsDoubleCyclicCode C ↔ ∀ (p : R[X]) (x : DoublePolyQuot R m n),
      x ∈ C.map (doubleCodewordPolyEquiv R m n).toLinearMap →
        p • x ∈ C.map (doubleCodewordPolyEquiv R m n).toLinearMap := by
  constructor
  · intro hC p
    refine Polynomial.induction_on' p (fun p₁ p₂ hp₁ hp₂ x hx ↦ ?_) (fun i c x hx ↦ ?_)
    · rw [add_smul]; exact Submodule.add_mem _ (hp₁ x hx) (hp₂ x hx)
    · obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hx
      have hwi : ((doubleCyclicShiftEquiv R m n) ^ i) w ∈ C := by
        simpa [doubleShiftInt_natCast] using hC.doubleShiftInt_mem (i : ℤ) hw
      rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_smul, C_smul_eq_smul_doublePolyQuot]
      refine Submodule.smul_mem _ c ?_
      rw [LinearEquiv.coe_toLinearMap, ← doubleCodewordPolyEquiv_pow_shift]
      exact Submodule.mem_map_of_mem hwi
  · intro hsmul w hw
    have hx := hsmul X _ (Submodule.mem_map_of_mem hw)
    rw [LinearEquiv.coe_toLinearMap, ← doubleCodewordPolyEquiv_doubleCyclicShift] at hx
    obtain ⟨u, hu, heq⟩ := Submodule.mem_map.mp hx
    exact (doubleCodewordPolyEquiv R m n).injective heq ▸ hu

/-- Over a commutative ring (`m ≠ 0`, `n ≠ 0`), `C` is double cyclic if and only if `C` is the
preimage under `doubleCodewordPolyEquiv R m n` of an `R[X]`-submodule of `DoublePolyQuot R m n`. -/
theorem isDoubleCyclicCode_iff_exists_submodule {m n : ℕ} [NeZero m] [NeZero n]
    {C : DoubleLinearCode R m n} :
    IsDoubleCyclicCode C ↔ ∃ M : Submodule R[X] (DoublePolyQuot R m n),
      C = (M.restrictScalars R).comap (doubleCodewordPolyEquiv R m n).toLinearMap := by
  refine ⟨fun hC ↦ ?_, ?_⟩
  · let S := C.map (doubleCodewordPolyEquiv R m n).toLinearMap
    refine ⟨{ carrier := S, zero_mem' := S.zero_mem, add_mem' := S.add_mem,
              smul_mem' := fun p x hx ↦ isDoubleCyclicCode_iff_smul_mem.mp hC p x hx }, ?_⟩
    ext w; change w ∈ C ↔ doubleCodewordPolyEquiv R m n w ∈ S; rw [Submodule.mem_map]
    exact ⟨fun hw ↦ ⟨w, hw, rfl⟩,
      fun ⟨u, hu, heq⟩ ↦ (doubleCodewordPolyEquiv R m n).injective heq ▸ hu⟩
  · rintro ⟨M, rfl⟩; rw [isDoubleCyclicCode_iff]; intro w hw
    rw [Submodule.mem_comap, Submodule.restrictScalars_mem, LinearEquiv.coe_toLinearMap] at hw ⊢
    rw [doubleCodewordPolyEquiv_doubleCyclicShift]; exact M.smul_mem X hw

/-- The double cyclic code of block lengths `(m, n)` generated as an `R[X]`-submodule in
`DoublePolyQuot R m n` by `(b | 0)` and `(l | a)`. -/
def doubleCyclicCodeOfPolys (m n : ℕ) [NeZero m] [NeZero n] (b l a : R[X]) :
    DoubleLinearCode R m n :=
  ((Submodule.span R[X]
    {mkDoublePolyQuot m n b 0, mkDoublePolyQuot m n l a}).restrictScalars R).comap
    (doubleCodewordPolyEquiv R m n).toLinearMap

/-- Defining equation for `doubleCyclicCodeOfPolys`. -/
theorem doubleCyclicCodeOfPolys_def (m n : ℕ) [NeZero m] [NeZero n] (b l a : R[X]) :
    doubleCyclicCodeOfPolys m n b l a = ((Submodule.span R[X]
      {mkDoublePolyQuot m n b 0, mkDoublePolyQuot m n l a}).restrictScalars R).comap
      (doubleCodewordPolyEquiv R m n).toLinearMap := (rfl)

/-- Every generator-pair code `doubleCyclicCodeOfPolys m n b l a` is double cyclic. -/
theorem isDoubleCyclicCode_doubleCyclicCodeOfPolys (m n : ℕ) [NeZero m] [NeZero n] (b l a : R[X]) :
    IsDoubleCyclicCode (doubleCyclicCodeOfPolys m n b l a) :=
  isDoubleCyclicCode_iff_exists_submodule.mpr ⟨_, rfl⟩

/-- Polynomial-pair membership characterization for `doubleCyclicCodeOfPolys m n b l a`. -/
theorem mem_doubleCyclicCodeOfPolys_iff {m n : ℕ} [NeZero m] [NeZero n] {b l a : R[X]}
    {w : (Fin m → R) × (Fin n → R)} :
    w ∈ doubleCyclicCodeOfPolys m n b l a ↔ ∃ p q : R[X],
      doubleCodewordPolyEquiv R m n w = mkDoublePolyQuot m n (p * b + q * l) (q * a) := by
  rw [doubleCyclicCodeOfPolys_def, Submodule.mem_comap, Submodule.restrictScalars_mem,
    LinearEquiv.coe_toLinearMap, Submodule.mem_span_pair]
  exact ⟨fun ⟨p, q, hpq⟩ ↦ ⟨p, q, by
      rw [← hpq, smul_mkDoublePolyQuot, smul_mkDoublePolyQuot, mul_zero, ← mkDoublePolyQuot_add,
        zero_add]⟩,
    fun ⟨p, q, hpq⟩ ↦ ⟨p, q, by
      rw [smul_mkDoublePolyQuot, smul_mkDoublePolyQuot, mul_zero, ← mkDoublePolyQuot_add,
        zero_add, hpq]⟩⟩

end DoublePolyQuot

/-! ### Canonical generator pairs, explicit basis, minimal generating set, and dimension -/

noncomputable section FieldStructure

variable {F : Type*} [Field F]

private lemma exists_monic_generator_of_mem_X_pow_sub_one {s : ℕ} [NeZero s] (I : Ideal F[X])
    (hXs : (X ^ s - 1 : F[X]) ∈ I) :
    ∃ g : F[X], g.Monic ∧ g ∣ X ^ s - 1 ∧ ∀ f : F[X], f ∈ I ↔ g ∣ f := by
  let g₀ : F[X] := Submodule.IsPrincipal.generator I
  have hlc : g₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr
    (ne_zero_of_dvd_X_pow_sub_one ((Submodule.IsPrincipal.mem_iff_generator_dvd I).mp hXs))
  let g : F[X] := C g₀.leadingCoeff⁻¹ * g₀
  have hg_mon : g.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc]
  have hiff : ∀ f : F[X], f ∈ I ↔ g ∣ f := fun f ↦ by
    rw [Submodule.IsPrincipal.mem_iff_generator_dvd, Polynomial.C_mul_dvd (inv_ne_zero hlc)]
  exact ⟨g, hg_mon, (hiff _).mp hXs, hiff⟩

private lemma div_X_pow_sub_one_props {s : ℕ} [NeZero s] {g : F[X]} (hg : g ∣ X ^ s - 1) :
    ((X ^ s - 1) / g) * g = X ^ s - 1 ∧ (X ^ s - 1) / g ≠ 0 ∧
      ((X ^ s - 1) / g).natDegree + g.natDegree = s := by
  have hg0 : g ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hg
  have hmul : ((X ^ s - 1) / g) * g = X ^ s - 1 := by
    rw [mul_comm]; exact EuclideanDomain.mul_div_cancel' hg0 hg
  have hq0 : (X ^ s - 1) / g ≠ 0 := ne_zero_of_dvd_X_pow_sub_one ⟨g, hmul.symm⟩
  exact ⟨hmul, hq0, by rw [← Polynomial.natDegree_mul hq0 hg0, hmul, ← C_1, natDegree_X_pow_sub_C]⟩

/-- **Structure theorem for double cyclic codes over a field**: every double cyclic code
`C : DoubleLinearCode F m n` (`m ≠ 0`, `n ≠ 0`) is generated by `(b | 0)` and `(l | a)` for monic
divisors `b ∣ X ^ m - 1` and `a ∣ X ^ n - 1` satisfying `l.degree < b.degree` and
`b ∣ l * ((X ^ n - 1) / a)` (equivalently `b ∣ l * ((X ^ n - 1) /ₘ a)` since `a` is monic). -/
theorem exists_generators_of_isDoubleCyclicCode {m n : ℕ} [NeZero m] [NeZero n]
    {C : DoubleLinearCode F m n} (hC : IsDoubleCyclicCode C) :
    ∃ b l a : F[X], b.Monic ∧ a.Monic ∧ b ∣ X ^ m - 1 ∧ a ∣ X ^ n - 1 ∧
      C = doubleCyclicCodeOfPolys m n b l a ∧ l.degree < b.degree ∧
      b ∣ l * ((X ^ n - 1) / a) := by
  let S := C.map (doubleCodewordPolyEquiv F m n).toLinearMap
  have hS_smul := isDoubleCyclicCode_iff_smul_mem.mp hC
  let I₁ : Ideal F[X] :=
    { carrier := {f : F[X] | mkDoublePolyQuot m n f 0 ∈ S}
      zero_mem' := by rw [Set.mem_ofPred_eq, mkDoublePolyQuot_zero]; exact S.zero_mem
      add_mem' := fun {f₁ f₂} hf₁ hf₂ ↦ by
        rw [Set.mem_ofPred_eq] at hf₁ hf₂ ⊢
        have h := S.add_mem hf₁ hf₂; rwa [← mkDoublePolyQuot_add, add_zero] at h
      smul_mem' := fun p {f} hf ↦ by
        rw [Set.mem_ofPred_eq] at hf ⊢
        rw [smul_eq_mul, ← mul_zero p, ← smul_mkDoublePolyQuot]; exact hS_smul p _ hf }
  let I₂ : Ideal F[X] :=
    { carrier := {g : F[X] | ∃ f : F[X], mkDoublePolyQuot m n f g ∈ S}
      zero_mem' := ⟨0, by rw [mkDoublePolyQuot_zero]; exact S.zero_mem⟩
      add_mem' := fun ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ ↦
        ⟨f₁ + f₂, by rw [mkDoublePolyQuot_add]; exact S.add_mem hf₁ hf₂⟩
      smul_mem' := fun p {g} ⟨f, hf⟩ ↦
        ⟨p * f, by rw [smul_eq_mul, ← smul_mkDoublePolyQuot]; exact hS_smul p _ hf⟩ }
  have hXm : (X ^ m - 1 : F[X]) ∈ I₁ := by
    change mkDoublePolyQuot m n (X ^ m - 1) 0 ∈ S
    rw [show mkDoublePolyQuot (R := F) m n (X ^ m - 1) 0 = 0 by
      rw [← mkDoublePolyQuot_zero F m n, mkDoublePolyQuot_eq_iff]; simp]
    exact S.zero_mem
  have hXn : (X ^ n - 1 : F[X]) ∈ I₂ :=
    ⟨0, by
      rw [show mkDoublePolyQuot (R := F) m n 0 (X ^ n - 1) = 0 by
        rw [← mkDoublePolyQuot_zero F m n, mkDoublePolyQuot_eq_iff]; simp]
      exact S.zero_mem⟩
  obtain ⟨b, hb_mon, hb_dvd, hb_iff⟩ := exists_monic_generator_of_mem_X_pow_sub_one I₁ hXm
  obtain ⟨a, ha_mon, ha_dvd, ha_iff⟩ := exists_monic_generator_of_mem_X_pow_sub_one I₂ hXn
  have hb_mem : mkDoublePolyQuot m n b 0 ∈ S := (hb_iff b).mpr dvd_rfl
  obtain ⟨l₀, hl₀_mem⟩ : ∃ f : F[X], mkDoublePolyQuot m n f a ∈ S := (ha_iff a).mpr dvd_rfl
  let l : F[X] := l₀ %ₘ b
  have hl_mem : mkDoublePolyQuot m n l a ∈ S := by
    have hsub : mkDoublePolyQuot m n l a =
        mkDoublePolyQuot m n l₀ a - (l₀ /ₘ b) • mkDoublePolyQuot m n b 0 := by
      rw [smul_mkDoublePolyQuot, mul_zero, ← mkDoublePolyQuot_sub, sub_zero]; congr 1
      have hdiv := Polynomial.modByMonic_add_div l₀ b
      calc l = (l + b * (l₀ /ₘ b)) - (l₀ /ₘ b) * b := by ring
        _ = l₀ - (l₀ /ₘ b) * b := by rw [hdiv]
    rw [hsub]; exact S.sub_mem hl₀_mem (hS_smul (l₀ /ₘ b) _ hb_mem)
  obtain ⟨hmul_a, _, _⟩ := div_X_pow_sub_one_props ha_dvd
  have hdiv : b ∣ l * ((X ^ n - 1) / a) := by
    rw [← hb_iff]; change mkDoublePolyQuot m n (l * ((X ^ n - 1) / a)) 0 ∈ S
    have hact := hS_smul ((X ^ n - 1) / a) _ hl_mem
    rw [smul_mkDoublePolyQuot, hmul_a, mul_comm ((X ^ n - 1) / a) l] at hact
    rwa [← show mkDoublePolyQuot m n (l * ((X ^ n - 1) / a)) (X ^ n - 1) =
        mkDoublePolyQuot m n (l * ((X ^ n - 1) / a)) 0 by rw [mkDoublePolyQuot_eq_iff]; simp]
  refine ⟨b, l, a, hb_mon, ha_mon, hb_dvd, ha_dvd, ?_, Polynomial.degree_modByMonic_lt l₀ hb_mon,
    hdiv⟩
  ext w; rw [mem_doubleCyclicCodeOfPolys_iff]; constructor
  · intro hw
    have hwS : doubleCodewordPolyEquiv F m n w ∈ S := Submodule.mem_map_of_mem hw
    rw [doubleCodewordPolyEquiv_apply] at hwS
    obtain ⟨q, hq⟩ := (ha_iff _).mp ⟨codewordToPoly w.1, hwS⟩
    have hdiff : mkDoublePolyQuot m n (codewordToPoly w.1 - q * l) 0 ∈ S := by
      have h := S.sub_mem hwS (hS_smul q _ hl_mem)
      rwa [smul_mkDoublePolyQuot, ← mkDoublePolyQuot_sub, hq, mul_comm a q, sub_self] at h
    obtain ⟨p, hp⟩ := (hb_iff _).mp hdiff
    refine ⟨p, q, ?_⟩
    rw [doubleCodewordPolyEquiv_apply, hq, mul_comm a q]; congr 1
    calc codewordToPoly w.1 = (codewordToPoly w.1 - q * l) + q * l := by ring
      _ = p * b + q * l := by rw [hp, mul_comm b p]
  · rintro ⟨p, q, hpq⟩
    have hmem : doubleCodewordPolyEquiv F m n w ∈ S := by
      rw [hpq]; have hsum := S.add_mem (hS_smul p _ hb_mem) (hS_smul q _ hl_mem)
      rwa [smul_mkDoublePolyQuot, smul_mkDoublePolyQuot, mul_zero, ← mkDoublePolyQuot_add,
        zero_add] at hsum
    obtain ⟨u, hu, heq⟩ := Submodule.mem_map.mp hmem
    exact (doubleCodewordPolyEquiv F m n).injective heq ▸ hu

/-- First block of canonical `F`-generators of `doubleCyclicCodeOfPolys m n b l a`, consisting of
the shifts `X ^ i • (b | 0)` for `0 ≤ i < m - b.natDegree`. -/
def doubleGenSetFst (m n : ℕ) [NeZero m] [NeZero n] (b : F[X]) :
    Finset ((Fin m → F) × (Fin n → F)) :=
  let _ := Classical.decEq F
  (Finset.range (m - b.natDegree)).image fun i ↦
    (doubleCodewordPolyEquiv F m n).symm ((X ^ i : F[X]) • mkDoublePolyQuot m n b 0)

/-- Second block of canonical `F`-generators of `doubleCyclicCodeOfPolys m n b l a`, consisting of
the shifts `X ^ j • (l | a)` for `0 ≤ j < n - a.natDegree`. -/
def doubleGenSetSnd (m n : ℕ) [NeZero m] [NeZero n] (l a : F[X]) :
    Finset ((Fin m → F) × (Fin n → F)) :=
  let _ := Classical.decEq F
  (Finset.range (n - a.natDegree)).image fun j ↦
    (doubleCodewordPolyEquiv F m n).symm ((X ^ j : F[X]) • mkDoublePolyQuot m n l a)

@[simp, grind =]
theorem mem_doubleGenSetFst_iff {m n : ℕ} [NeZero m] [NeZero n] {b : F[X]}
    {w : (Fin m → F) × (Fin n → F)} :
    w ∈ doubleGenSetFst m n b ↔ ∃ i < m - b.natDegree,
      (doubleCodewordPolyEquiv F m n).symm ((X ^ i : F[X]) • mkDoublePolyQuot m n b 0) = w := by
  classical
  change w ∈ (Finset.range (m - b.natDegree)).image _ ↔ _
  simp only [Finset.mem_image, Finset.mem_range]

@[simp, grind =]
theorem mem_doubleGenSetSnd_iff {m n : ℕ} [NeZero m] [NeZero n] {l a : F[X]}
    {w : (Fin m → F) × (Fin n → F)} :
    w ∈ doubleGenSetSnd m n l a ↔ ∃ j < n - a.natDegree,
      (doubleCodewordPolyEquiv F m n).symm ((X ^ j : F[X]) • mkDoublePolyQuot m n l a) = w := by
  classical
  change w ∈ (Finset.range (n - a.natDegree)).image _ ↔ _
  simp only [Finset.mem_image, Finset.mem_range]

private lemma eq_zero_of_degree_lt_of_X_pow_sub_one_dvd_mul {s : ℕ} [NeZero s] {g P : F[X]}
    (hg : g ∣ X ^ s - 1) (hP : P.degree < ((s - g.natDegree : ℕ) : WithBot ℕ))
    (hdvd : (X ^ s - 1 : F[X]) ∣ P * g) : P = 0 := by
  by_contra hP0
  have hg0 := ne_zero_of_dvd_X_pow_sub_one hg
  have hgs := natDegree_le_of_dvd_X_pow_sub_one hg
  have hP_deg := (Polynomial.natDegree_lt_iff_degree_lt hP0).mpr hP
  have hle := Polynomial.natDegree_le_of_dvd hdvd (mul_ne_zero hP0 hg0)
  rw [← C_1, natDegree_X_pow_sub_C, Polynomial.natDegree_mul hP0 hg0] at hle; omega

private lemma eq_of_lt_sub_natDegree_of_dvd {s i₁ i₂ : ℕ} [NeZero s] {g : F[X]}
    (hg : g ∣ X ^ s - 1) (hi₁ : i₁ < s - g.natDegree) (hi₂ : i₂ < s - g.natDegree)
    (hdvd : (X ^ s - 1 : F[X]) ∣ X ^ i₁ * g - X ^ i₂ * g) : i₁ = i₂ := by
  rw [← sub_mul] at hdvd
  have hdeg : (X ^ i₁ - X ^ i₂ : F[X]).degree < ((s - g.natDegree : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_sub_le _ _).trans_lt
      (max_lt (by rw [Polynomial.degree_X_pow]; exact Nat.cast_lt.mpr hi₁)
        (by rw [Polynomial.degree_X_pow]; exact Nat.cast_lt.mpr hi₂))
  simpa using congrArg Polynomial.natDegree
    (sub_eq_zero.mp (eq_zero_of_degree_lt_of_X_pow_sub_one_dvd_mul hg hdeg hdvd))

/-- Cardinality of `doubleGenSetFst m n b` when `b ∣ X ^ m - 1`. -/
theorem card_doubleGenSetFst {m n : ℕ} [NeZero m] [NeZero n] {b : F[X]} (hb : b ∣ X ^ m - 1) :
    #(doubleGenSetFst m n b) = m - b.natDegree := by
  classical
  change #((Finset.range (m - b.natDegree)).image _) = _
  rw [Finset.card_image_of_injOn, Finset.card_range]; intro i₁ hi₁ i₂ hi₂ heq
  have hq := congrArg (doubleCodewordPolyEquiv F m n) heq
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, smul_mkDoublePolyQuot,
    smul_mkDoublePolyQuot, mul_zero, mkDoublePolyQuot_eq_iff] at hq
  exact eq_of_lt_sub_natDegree_of_dvd hb (Finset.mem_range.mp (Finset.mem_coe.mp hi₁))
    (Finset.mem_range.mp (Finset.mem_coe.mp hi₂)) hq.1

/-- Cardinality of `doubleGenSetSnd m n l a` when `a ∣ X ^ n - 1`. -/
theorem card_doubleGenSetSnd {m n : ℕ} [NeZero m] [NeZero n] (l : F[X]) {a : F[X]}
    (ha : a ∣ X ^ n - 1) : #(doubleGenSetSnd m n l a) = n - a.natDegree := by
  classical
  change #((Finset.range (n - a.natDegree)).image _) = _
  rw [Finset.card_image_of_injOn, Finset.card_range]; intro j₁ hj₁ j₂ hj₂ heq
  have hq := congrArg (doubleCodewordPolyEquiv F m n) heq
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, smul_mkDoublePolyQuot,
    smul_mkDoublePolyQuot, mkDoublePolyQuot_eq_iff] at hq
  exact eq_of_lt_sub_natDegree_of_dvd ha (Finset.mem_range.mp (Finset.mem_coe.mp hj₁))
    (Finset.mem_range.mp (Finset.mem_coe.mp hj₂)) hq.2

/-- `doubleGenSetFst m n b` and `doubleGenSetSnd m n l a` are disjoint whenever `a ∣ X ^ n - 1`. -/
theorem disjoint_doubleGenSetFst_doubleGenSetSnd {m n : ℕ} [NeZero m] [NeZero n] (b l : F[X])
    {a : F[X]} (ha : a ∣ X ^ n - 1) :
    Disjoint (doubleGenSetFst m n b) (doubleGenSetSnd m n l a) := by
  rw [Finset.disjoint_left]; intro w hw₁ hw₂
  obtain ⟨i, _, rfl⟩ := mem_doubleGenSetFst_iff.mp hw₁
  obtain ⟨j, hj, heq⟩ := mem_doubleGenSetSnd_iff.mp hw₂
  have hq := congrArg (doubleCodewordPolyEquiv F m n) heq
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, smul_mkDoublePolyQuot,
    smul_mkDoublePolyQuot, mul_zero, mkDoublePolyQuot_eq_iff, sub_zero] at hq
  exact pow_ne_zero j Polynomial.X_ne_zero (eq_zero_of_degree_lt_of_X_pow_sub_one_dvd_mul ha
    (by rw [Polynomial.degree_X_pow]; exact Nat.cast_lt.mpr hj) hq.2)

private lemma dvd_mul_of_X_pow_sub_one_dvd_mul {n : ℕ} [NeZero n] {b l a q : F[X]}
    (ha : a ∣ X ^ n - 1) (hdiv : b ∣ l * ((X ^ n - 1) / a))
    (hq : (X ^ n - 1 : F[X]) ∣ q * a) : b ∣ q * l := by
  obtain ⟨hmul, _, _⟩ := div_X_pow_sub_one_props ha
  rw [← hmul, mul_dvd_mul_iff_right (ne_zero_of_dvd_X_pow_sub_one ha)] at hq
  obtain ⟨u, rfl⟩ := hq
  rw [show ((X ^ n - 1) / a) * u * l = u * (l * ((X ^ n - 1) / a)) by ring]
  exact dvd_mul_of_dvd_right hdiv u

private lemma sum_range_coeff_smul_eq {m n k : ℕ} (p : F[X])
    (hp : p.degree < (k : WithBot ℕ)) (x : DoublePolyQuot F m n) :
    ∑ i ∈ Finset.range k, p.coeff i • ((X ^ i : F[X]) • x) = p • x := by
  have hp_sum : ∑ i ∈ Finset.range k, C (p.coeff i) * X ^ i = p := by
    ext j
    change (Polynomial.lcoeff F j) (∑ i ∈ Finset.range k, C (p.coeff i) * X ^ i) = p.coeff j
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hj
    · rfl
    · exact (Polynomial.coeff_eq_zero_of_degree_lt
        (hp.trans_le (Nat.cast_le.mpr (Nat.not_lt.mp hj)))).symm
  conv_rhs => rw [← hp_sum]
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_smul, C_smul_eq_smul_doublePolyQuot]

/-- When `b ∣ X ^ m - 1`, `a ∣ X ^ n - 1`, and `b ∣ l * ((X ^ n - 1) / a)`, the union
`doubleGenSetFst m n b ∪ doubleGenSetSnd m n l a` spans `doubleCyclicCodeOfPolys m n b l a` over
`F`. -/
theorem span_doubleGenSet [DecidableEq F] {m n : ℕ} [NeZero m] [NeZero n] {b l a : F[X]}
    (hb : b ∣ X ^ m - 1) (ha : a ∣ X ^ n - 1) (hdiv : b ∣ l * ((X ^ n - 1) / a)) :
    Submodule.span F ((doubleGenSetFst m n b ∪ doubleGenSetSnd m n l a :
      Finset ((Fin m → F) × (Fin n → F))) : Set ((Fin m → F) × (Fin n → F))) =
      doubleCyclicCodeOfPolys m n b l a := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]; intro w hw
    rw [Finset.mem_coe, Finset.mem_union] at hw
    rw [SetLike.mem_coe, mem_doubleCyclicCodeOfPolys_iff]
    rcases hw with hw₁ | hw₂
    · obtain ⟨i, _, rfl⟩ := mem_doubleGenSetFst_iff.mp hw₁
      exact ⟨X ^ i, 0, by rw [LinearEquiv.apply_symm_apply, smul_mkDoublePolyQuot, mul_zero,
        zero_mul, zero_mul, add_zero]⟩
    · obtain ⟨j, _, rfl⟩ := mem_doubleGenSetSnd_iff.mp hw₂
      exact ⟨0, X ^ j, by
        rw [LinearEquiv.apply_symm_apply, smul_mkDoublePolyQuot, zero_mul, zero_add]⟩
  · intro w hw
    obtain ⟨p₀, q₀, hpq₀⟩ := mem_doubleCyclicCodeOfPolys_iff.mp hw
    obtain ⟨hmul_a, hh_a0, hsum_a⟩ := div_X_pow_sub_one_props ha
    obtain ⟨hmul_b, hh_b0, hsum_b⟩ := div_X_pow_sub_one_props hb
    set h_a : F[X] := (X ^ n - 1) / a
    set h_b : F[X] := (X ^ m - 1) / b
    have hh_a_deg : h_a.degree = ((n - a.natDegree : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hh_a0]; exact congrArg Nat.cast (by omega)
    have hh_b_deg : h_b.degree = ((m - b.natDegree : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hh_b0]; exact congrArg Nat.cast (by omega)
    let q : F[X] := q₀ % h_a
    let s : F[X] := q₀ / h_a
    have hq_eq : h_a * s + q = q₀ := EuclideanDomain.div_add_mod q₀ h_a
    have hq_deg : q.degree < ((n - a.natDegree : ℕ) : WithBot ℕ) :=
      hh_a_deg ▸ Polynomial.degree_mod_lt q₀ hh_a0
    obtain ⟨t, ht⟩ := hdiv
    let p₁ : F[X] := p₀ + s * t
    let p : F[X] := p₁ % h_b
    let r : F[X] := p₁ / h_b
    have hp_eq : h_b * r + p = p₁ := EuclideanDomain.div_add_mod p₁ h_b
    have hp_deg : p.degree < ((m - b.natDegree : ℕ) : WithBot ℕ) :=
      hh_b_deg ▸ Polynomial.degree_mod_lt p₁ hh_b0
    have hw_eq :
        doubleCodewordPolyEquiv F m n w = mkDoublePolyQuot m n (p * b + q * l) (q * a) := by
      rw [hpq₀, mkDoublePolyQuot_eq_iff]
      refine ⟨⟨r, ?_⟩, ⟨s, ?_⟩⟩
      · calc (p₀ * b + q₀ * l) - (p * b + q * l)
            = p₀ * b + (h_a * s + q) * l - (p * b + q * l) := by rw [hq_eq]
          _ = p₀ * b + s * (l * h_a) - p * b := by ring
          _ = p₁ * b - p * b := by rw [ht]; dsimp [p₁]; ring
          _ = (X ^ m - 1) * r := by rw [← hp_eq, ← hmul_b]; ring
      · rw [← hq_eq, ← hmul_a]; ring
    have hw_decomp : w =
        (∑ i ∈ Finset.range (m - b.natDegree),
          p.coeff i • (doubleCodewordPolyEquiv F m n).symm
            ((X ^ i : F[X]) • mkDoublePolyQuot m n b 0)) +
        (∑ j ∈ Finset.range (n - a.natDegree),
          q.coeff j • (doubleCodewordPolyEquiv F m n).symm
            ((X ^ j : F[X]) • mkDoublePolyQuot m n l a)) := by
      apply (doubleCodewordPolyEquiv F m n).injective
      rw [map_add, map_sum, map_sum]; simp only [map_smul, LinearEquiv.apply_symm_apply]
      rw [sum_range_coeff_smul_eq p hp_deg, sum_range_coeff_smul_eq q hq_deg,
        smul_mkDoublePolyQuot, smul_mkDoublePolyQuot, mul_zero, ← mkDoublePolyQuot_add, zero_add,
        hw_eq]
    rw [hw_decomp]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union.mpr
        (Or.inl (mem_doubleGenSetFst_iff.mpr ⟨i, Finset.mem_range.mp hi, rfl⟩))))))
      (Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union.mpr
          (Or.inr (mem_doubleGenSetSnd_iff.mpr ⟨j, Finset.mem_range.mp hj, rfl⟩))))))

private lemma linearIndependent_sum_gen {m n : ℕ} [NeZero m] [NeZero n] {b : F[X]} (l : F[X])
    {a : F[X]} (hb : b ∣ X ^ m - 1) (ha : a ∣ X ^ n - 1) :
    LinearIndependent F (Sum.elim
      (fun i : Fin (m - b.natDegree) ↦
        (doubleCodewordPolyEquiv F m n).symm ((X ^ (i : ℕ) : F[X]) • mkDoublePolyQuot m n b 0))
      (fun j : Fin (n - a.natDegree) ↦
        (doubleCodewordPolyEquiv F m n).symm
          ((X ^ (j : ℕ) : F[X]) • mkDoublePolyQuot m n l a))) := by
  rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fintype.sum_sum_type] at hg
  have hq := congrArg (doubleCodewordPolyEquiv F m n) hg
  rw [map_zero, map_add, map_sum, map_sum] at hq
  simp only [Sum.elim_inl, Sum.elim_inr, map_smul, LinearEquiv.apply_symm_apply] at hq
  let P : F[X] := codewordToPoly (fun i : Fin (m - b.natDegree) ↦ g (Sum.inl i))
  let Q : F[X] := codewordToPoly (fun j : Fin (n - a.natDegree) ↦ g (Sum.inr j))
  have hP_deg : P.degree < ((m - b.natDegree : ℕ) : WithBot ℕ) := degree_codewordToPoly_lt _
  have hQ_deg : Q.degree < ((n - a.natDegree : ℕ) : WithBot ℕ) := degree_codewordToPoly_lt _
  have hP_eq : (∑ x : Fin (m - b.natDegree),
      g (Sum.inl x) • (X ^ (x : ℕ) : F[X]) • mkDoublePolyQuot m n b 0) =
      P • mkDoublePolyQuot m n b 0 := by
    rw [← sum_range_coeff_smul_eq P hP_deg, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [coeff_codewordToPoly]
  have hQ_eq : (∑ x : Fin (n - a.natDegree),
      g (Sum.inr x) • (X ^ (x : ℕ) : F[X]) • mkDoublePolyQuot m n l a) =
      Q • mkDoublePolyQuot m n l a := by
    rw [← sum_range_coeff_smul_eq Q hQ_deg, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [coeff_codewordToPoly]
  rw [hP_eq, hQ_eq, smul_mkDoublePolyQuot, smul_mkDoublePolyQuot, mul_zero,
    ← mkDoublePolyQuot_add, zero_add, ← mkDoublePolyQuot_zero F m n, mkDoublePolyQuot_eq_iff,
    sub_zero, sub_zero] at hq
  have hQ0 : Q = 0 := eq_zero_of_degree_lt_of_X_pow_sub_one_dvd_mul ha hQ_deg hq.2
  rw [hQ0, zero_mul, add_zero] at hq
  have hP0 : P = 0 := eq_zero_of_degree_lt_of_X_pow_sub_one_dvd_mul hb hP_deg hq.1
  rintro (i | j)
  · simpa [P] using congrArg (fun f : F[X] ↦ f.coeff (i : ℕ)) hP0
  · simpa [Q] using congrArg (fun f : F[X] ↦ f.coeff (j : ℕ)) hQ0

/-- Linear independence over `F` of `doubleGenSetFst m n b ∪ doubleGenSetSnd m n l a` whenever
`b ∣ X ^ m - 1` and `a ∣ X ^ n - 1`. -/
theorem linearIndependent_doubleGenSet [DecidableEq F] {m n : ℕ} [NeZero m] [NeZero n]
    {b : F[X]} (l : F[X]) {a : F[X]} (hb : b ∣ X ^ m - 1) (ha : a ∣ X ^ n - 1) :
    LinearIndepOn F id ((doubleGenSetFst m n b ∪ doubleGenSetSnd m n l a :
      Finset ((Fin m → F) × (Fin n → F))) : Set ((Fin m → F) × (Fin n → F))) := by
  let e : Fin (m - b.natDegree) ⊕ Fin (n - a.natDegree) → ((Fin m → F) × (Fin n → F)) :=
    Sum.elim
      (fun i ↦ (doubleCodewordPolyEquiv F m n).symm
        ((X ^ (i : ℕ) : F[X]) • mkDoublePolyQuot m n b 0))
      (fun j ↦ (doubleCodewordPolyEquiv F m n).symm
        ((X ^ (j : ℕ) : F[X]) • mkDoublePolyQuot m n l a))
  have hli : LinearIndependent F e := linearIndependent_sum_gen l hb ha
  have hrange : Set.range e = ((doubleGenSetFst m n b ∪ doubleGenSetSnd m n l a :
      Finset ((Fin m → F) × (Fin n → F))) : Set ((Fin m → F) × (Fin n → F))) := by
    ext w; simp only [Set.mem_range, Finset.mem_coe, Finset.mem_union, mem_doubleGenSetFst_iff,
      mem_doubleGenSetSnd_iff, Sum.exists, e, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun h ↦ h.imp (fun ⟨i, hi⟩ ↦ ⟨i.val, i.isLt, hi⟩) (fun ⟨j, hj⟩ ↦ ⟨j.val, j.isLt, hj⟩),
      fun h ↦ h.imp (fun ⟨i, hi, hw⟩ ↦ ⟨⟨i, hi⟩, hw⟩) (fun ⟨j, hj, hw⟩ ↦ ⟨⟨j, hj⟩, hw⟩)⟩
  rw [← hrange, ← linearIndependent_subtype_iff]
  convert hli.comp (Equiv.ofInjective e hli.injective).symm
    (Equiv.ofInjective e hli.injective).symm.injective
  ext x : 1
  exact (congrArg Subtype.val ((Equiv.ofInjective e hli.injective).apply_symm_apply x)).symm

/-- **Dimension formula**: over any field `F` (`m ≠ 0`, `n ≠ 0`), if `b ∣ X ^ m - 1`,
`a ∣ X ^ n - 1`, and `b ∣ l * ((X ^ n - 1) / a)`, then
`Module.finrank F (doubleCyclicCodeOfPolys m n b l a) = (m - b.natDegree) + (n - a.natDegree)`. -/
theorem finrank_doubleCyclicCodeOfPolys {m n : ℕ} [NeZero m] [NeZero n] {b l a : F[X]}
    (hb : b ∣ X ^ m - 1) (ha : a ∣ X ^ n - 1) (hdiv : b ∣ l * ((X ^ n - 1) / a)) :
    Module.finrank F (doubleCyclicCodeOfPolys m n b l a) =
      (m - b.natDegree) + (n - a.natDegree) := by
  classical rw [← span_doubleGenSet hb ha hdiv,
    finrank_span_finset_eq_card (linearIndependent_doubleGenSet l hb ha),
    Finset.card_union_of_disjoint (disjoint_doubleGenSetFst_doubleGenSetSnd b l ha),
    card_doubleGenSetFst hb, card_doubleGenSetSnd l ha]

/-- **Minimal generating set property**: every proper subset `T` of
`doubleGenSetFst m n b ∪ doubleGenSetSnd m n l a` spans a proper `F`-subspace of
`doubleCyclicCodeOfPolys m n b l a`. -/
theorem span_lt_of_ssubset_doubleGenSet [DecidableEq F] {m n : ℕ} [NeZero m] [NeZero n]
    {b l a : F[X]} (hb : b ∣ X ^ m - 1) (ha : a ∣ X ^ n - 1)
    (hdiv : b ∣ l * ((X ^ n - 1) / a)) {T : Set ((Fin m → F) × (Fin n → F))}
    (hT : T ⊂ ((doubleGenSetFst m n b ∪ doubleGenSetSnd m n l a :
      Finset ((Fin m → F) × (Fin n → F))) : Set ((Fin m → F) × (Fin n → F)))) :
    Submodule.span F T < doubleCyclicCodeOfPolys m n b l a := by
  classical
  set S := doubleGenSetFst m n b ∪ doubleGenSetSnd m n l a
  let _ : Fintype T := (S.finite_toSet.subset hT.subset).fintype
  refine span_lt_of_subset_of_card_lt_finrank
    (by rw [← span_doubleGenSet hb ha hdiv]; exact hT.subset.trans Submodule.subset_span) ?_
  rw [finrank_doubleCyclicCodeOfPolys hb ha hdiv, ← card_doubleGenSetFst (n := n) hb,
    ← card_doubleGenSetSnd (m := m) l ha,
    ← Finset.card_union_of_disjoint (disjoint_doubleGenSetFst_doubleGenSetSnd b l ha)]
  exact Finset.card_lt_card (by rwa [← Finset.coe_ssubset, Set.coe_toFinset])

/-- **Cardinality formula**: over a finite field `F` (`m ≠ 0`, `n ≠ 0`), if `b ∣ X ^ m - 1`,
`a ∣ X ^ n - 1`, and `b ∣ l * ((X ^ n - 1) / a)`, then `Nat.card` of
`doubleCyclicCodeOfPolys m n b l a` equals `(Fintype.card F) ^ (m + n - b.natDegree - a.natDegree)`.
-/
theorem natCard_doubleCyclicCodeOfPolys [Fintype F] {m n : ℕ} [NeZero m] [NeZero n]
    {b l a : F[X]} (hb : b ∣ X ^ m - 1) (ha : a ∣ X ^ n - 1)
    (hdiv : b ∣ l * ((X ^ n - 1) / a)) :
    Nat.card (doubleCyclicCodeOfPolys m n b l a) =
      (Fintype.card F) ^ (m + n - b.natDegree - a.natDegree) := by
  have := natDegree_le_of_dvd_X_pow_sub_one hb; have := natDegree_le_of_dvd_X_pow_sub_one ha
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card,
    finrank_doubleCyclicCodeOfPolys hb ha hdiv]; congr 1; omega

end FieldStructure

/-! ### Coordinate reversal and characteristic-two reversibility criterion -/

section ReversalSemiring

/-- Coordinate reversal linear equivalence on `Fin n → R`, induced by `Fin.revPerm`. -/
def wordReverse (R : Type*) [Semiring R] (n : ℕ) : (Fin n → R) ≃ₗ[R] (Fin n → R) :=
  LinearEquiv.funCongrLeft R R Fin.revPerm

/-- Defining equation for `wordReverse`. -/
theorem wordReverse_def (R : Type*) [Semiring R] (n : ℕ) :
    wordReverse R n = LinearEquiv.funCongrLeft R R Fin.revPerm := (rfl)

/-- Double coordinate reversal on `(Fin m → R) × (Fin n → R)`, reversing the first `m` and last `n`
coordinates independently. -/
def doubleReverse (R : Type*) [Semiring R] (m n : ℕ) :
    ((Fin m → R) × (Fin n → R)) ≃ₗ[R] ((Fin m → R) × (Fin n → R)) :=
  (wordReverse R m).prodCongr (wordReverse R n)

/-- Defining equation for `doubleReverse`. -/
theorem doubleReverse_def (R : Type*) [Semiring R] (m n : ℕ) :
    doubleReverse R m n = (wordReverse R m).prodCongr (wordReverse R n) := (rfl)

variable {R : Type*} [Semiring R]

@[simp, grind =]
theorem wordReverse_apply (n : ℕ) (v : Fin n → R) (i : Fin n) : wordReverse R n v i = v i.rev := rfl

@[simp, grind =]
theorem wordReverse_symm (n : ℕ) : (wordReverse R n).symm = wordReverse R n := by ext v i; rfl

@[simp]
theorem wordReverse_wordReverse (n : ℕ) (v : Fin n → R) :
    wordReverse R n (wordReverse R n v) = v := by ext i; simp

@[simp, grind =]
theorem doubleReverse_apply (m n : ℕ) (w : (Fin m → R) × (Fin n → R)) :
    doubleReverse R m n w = (wordReverse R m w.1, wordReverse R n w.2) := rfl

@[simp, grind =]
theorem doubleReverse_symm (m n : ℕ) :
    (doubleReverse R m n).symm = doubleReverse R m n := by ext w i <;> rfl

/-- Reversing a double codeword twice returns the original codeword. -/
theorem doubleReverse_doubleReverse (m n : ℕ) (w : (Fin m → R) × (Fin n → R)) :
    doubleReverse R m n (doubleReverse R m n w) = w := by ext i <;> simp

private lemma wordReverse_cyclicShiftEquiv_symm (s : ℕ) (v : Fin s → R) :
    wordReverse R s ((cyclicShiftEquiv R s).symm v) = cyclicShift R s (wordReverse R s v) := by
  cases s with
  | zero => ext i; exact Fin.elim0 i
  | succ k =>
    ext i; rw [wordReverse_apply, cyclicShiftEquiv_symm_apply, cyclicShift_apply, wordReverse_apply]
    congr 1; refine Fin.ext ?_
    rw [cyclicShiftPerm_apply_val, Fin.val_rev, Fin.val_rev, cyclicShiftPerm_symm_apply_val]
    by_cases hi : (i : ℕ) = 0
    · simp [hi, Nat.mod_eq_of_lt (Nat.lt_succ_self k)]
    · have := i.isLt
      rw [show k + 1 - ((i : ℕ) + 1) + 1 = k + 1 - (i : ℕ) by omega, Nat.mod_eq_of_lt (by omega),
        show (i : ℕ) + (k + 1 - 1) = ((i : ℕ) - 1) + (k + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]; omega

private lemma doubleCyclicShift_doubleReverse (m n : ℕ) (w : (Fin m → R) × (Fin n → R)) :
    doubleCyclicShift R m n (doubleReverse R m n w) =
      doubleReverse R m n ((doubleCyclicShiftEquiv R m n).symm w) := by
  rw [doubleReverse_apply, doubleCyclicShift_apply, doubleCyclicShiftEquiv_symm_apply,
    doubleReverse_apply, wordReverse_cyclicShiftEquiv_symm, wordReverse_cyclicShiftEquiv_symm]

/-- The **reversed double code** `C.map (doubleReverse R m n)` of a double linear code `C`. -/
def reverseDoubleCode {m n : ℕ} (C : DoubleLinearCode R m n) : DoubleLinearCode R m n :=
  C.map (doubleReverse R m n).toLinearMap

/-- Defining equation for `reverseDoubleCode`. -/
theorem reverseDoubleCode_def {m n : ℕ} (C : DoubleLinearCode R m n) :
    reverseDoubleCode C = C.map (doubleReverse R m n).toLinearMap := rfl

@[simp, grind =]
theorem mem_reverseDoubleCode_iff {m n : ℕ} {C : DoubleLinearCode R m n}
    {w : (Fin m → R) × (Fin n → R)} :
    w ∈ reverseDoubleCode C ↔ doubleReverse R m n w ∈ C := by
  rw [reverseDoubleCode_def, Submodule.mem_map]
  refine ⟨fun ⟨u, hu, heq⟩ ↦ ?_, fun hw ↦ ⟨doubleReverse R m n w, hw, by simp⟩⟩
  rw [LinearEquiv.coe_toLinearMap] at heq; rwa [← heq, doubleReverse_doubleReverse]

/-- A double linear code `C` is **reversible** if `doubleReverse R m n w ∈ C` for every `w ∈ C`. -/
def IsReversibleDoubleCode {m n : ℕ} (C : DoubleLinearCode R m n) : Prop :=
  ∀ w ∈ C, doubleReverse R m n w ∈ C

@[simp, grind =]
theorem isReversibleDoubleCode_iff {m n : ℕ} {C : DoubleLinearCode R m n} :
    IsReversibleDoubleCode C ↔ ∀ w ∈ C, doubleReverse R m n w ∈ C := Iff.rfl

/-- `C` is reversible if and only if `reverseDoubleCode C = C`. -/
theorem isReversibleDoubleCode_iff_reverseDoubleCode_eq {m n : ℕ} {C : DoubleLinearCode R m n} :
    IsReversibleDoubleCode C ↔ reverseDoubleCode C = C :=
  ⟨fun h ↦ by ext w; rw [mem_reverseDoubleCode_iff]; exact ⟨fun hw ↦ by simpa using h _ hw, h w⟩,
    fun h w hw ↦ by rw [← mem_reverseDoubleCode_iff, h]; exact hw⟩

/-- The reversed code `reverseDoubleCode C` of any double cyclic code `C` is double cyclic. -/
theorem IsDoubleCyclicCode.reverseDoubleCode {m n : ℕ} {C : DoubleLinearCode R m n}
    (hC : IsDoubleCyclicCode C) : IsDoubleCyclicCode (CodingTheory.reverseDoubleCode C) := by
  rw [isDoubleCyclicCode_iff]; intro y hy; rw [mem_reverseDoubleCode_iff] at hy ⊢
  have h : (doubleCyclicShiftEquiv R m n).symm (doubleReverse R m n y) ∈ C := by
    simpa [doubleShiftInt_def] using hC.doubleShiftInt_mem (-1) hy
  rwa [show doubleReverse R m n (doubleCyclicShift R m n y) =
      (doubleCyclicShiftEquiv R m n).symm (doubleReverse R m n y) from
    (doubleReverse R m n).injective (by
      rw [doubleReverse_doubleReverse, ← doubleCyclicShift_doubleReverse,
        doubleReverse_doubleReverse])]

end ReversalSemiring

noncomputable section ReversibilityCriterion

private lemma codewordToPoly_wordReverse {R : Type*} [Semiring R] {s : ℕ} [NeZero s]
    (v : Fin s → R) :
    codewordToPoly (wordReverse R s v) =
      (codewordToPoly v).reverse * X ^ (s - 1 - (codewordToPoly v).natDegree) := by
  have hpos : 0 < s := NeZero.pos s
  have hdeg : (codewordToPoly v).natDegree ≤ s - 1 :=
    Nat.le_sub_one_of_lt (natDegree_codewordToPoly_lt v)
  have href : Polynomial.reflect (s - 1) (codewordToPoly v) =
      (codewordToPoly v).reverse * X ^ (s - 1 - (codewordToPoly v).natDegree) := by
    ext k; rw [coeff_reflect, coeff_mul_X_pow']
    split_ifs with hk
    · rw [coeff_reverse]
      by_cases hkN : k ≤ s - 1
      · rw [revAt_le hkN, revAt_le (by omega)]; congr 1; omega
      · rw [revAt_eq_self_of_lt (Nat.lt_of_not_ge hkN), revAt_eq_self_of_lt (by omega),
          coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
    · rw [revAt_le (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
  rw [← href]; ext k; rw [coeff_reflect]
  by_cases hk : k < s
  · rw [revAt_le (by omega)]
    have hidx : (⟨k, hk⟩ : Fin s).rev = ⟨s - 1 - k, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    rw [show k = ((⟨k, hk⟩ : Fin s) : ℕ) from rfl, coeff_codewordToPoly, wordReverse_apply, hidx]
    exact (coeff_codewordToPoly v ⟨s - 1 - k, by omega⟩).symm
  · rw [revAt_eq_self_of_lt (by omega), coeff_codewordToPoly_of_ge _ (by omega),
      coeff_codewordToPoly_of_ge _ (by omega)]

private lemma codewordPolyEquiv_wordReverse_polyToCodeword {R : Type*} [CommRing R] {s : ℕ}
    [NeZero s] {f : R[X]} (hf : f.natDegree < s) :
    codewordPolyEquiv R s (wordReverse R s (polyToCodeword s f)) =
      Ideal.Quotient.mk _ (f.reverse * X ^ (s - 1 - f.natDegree)) := by
  rw [codewordPolyEquiv_apply, codewordToPoly_wordReverse,
    codewordToPoly_polyToCodeword_of_natDegree_lt hf]

private lemma isCoprime_X_pow_of_dvd_X_pow_sub_one {F : Type*} [Field F] {s : ℕ} [NeZero s]
    {g : F[X]} (hg : g ∣ X ^ s - 1) (r : ℕ) : IsCoprime g (X ^ r) := by
  have hev0 : g.eval 0 ≠ 0 := eval_zero_ne_zero_of_dvd_X_pow_sub_one hg
  refine (?_ : IsCoprime g X).pow_right
  refine ⟨C (g.eval 0)⁻¹, -(C (g.eval 0)⁻¹ * (g /ₘ X)), ?_⟩
  have hdiv := Polynomial.modByMonic_add_div g X
  rw [show g %ₘ X = C (g.eval 0) by simpa using Polynomial.modByMonic_X_sub_C_eq_C_eval g 0] at hdiv
  calc C (g.eval 0)⁻¹ * g + -(C (g.eval 0)⁻¹ * (g /ₘ X)) * X
      = C (g.eval 0)⁻¹ * ((C (g.eval 0) + X * (g /ₘ X)) - X * (g /ₘ X)) := by rw [hdiv]; ring
    _ = 1 := by rw [add_sub_cancel_right, ← map_mul, inv_mul_cancel₀ hev0, map_one]

private lemma eq_reverse_of_wordReverse_mem_cyclicCodeOfGenPoly {F : Type*} [Field F] [CharP F 2]
    {s : ℕ} [NeZero s] {g : F[X]} (hg : g ∣ X ^ s - 1)
    (hrev : ∀ v ∈ cyclicCodeOfGenPoly s g, wordReverse F s v ∈ cyclicCodeOfGenPoly s g) :
    g = g.reverse := by
  have hg0 : g ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hg
  rcases eq_or_lt_of_le (natDegree_le_of_dvd_X_pow_sub_one hg) with hdeg_eq | hdeg_lt
  · obtain ⟨hmul, hq0, hsum⟩ := div_X_pow_sub_one_props hg
    have hq_deg : ((X ^ s - 1) / g).natDegree = 0 := by omega
    set c : F := ((X ^ s - 1) / g).coeff 0
    have hq_c : (X ^ s - 1) / g = C c := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
    have hc0 : c ≠ 0 := fun h0 ↦ hq0 (by rw [hq_c, h0, map_zero])
    have hg_eq : g = C c⁻¹ * (X ^ s - 1) := by
      rw [← hmul, hq_c, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
    rw [hg_eq, Polynomial.reverse_mul_of_domain, Polynomial.reverse_C, reverse_X_pow_sub_one,
      CharTwo.neg_eq]
  · have hu_mem : polyToCodeword s g ∈ cyclicCodeOfGenPoly s g := by
      rw [mem_cyclicCodeOfGenPoly, codewordToPoly_polyToCodeword_of_natDegree_lt hdeg_lt]
    have hrev_u := hrev _ hu_mem
    rw [mem_cyclicCodeOfGenPoly, codewordToPoly_wordReverse,
      codewordToPoly_polyToCodeword_of_natDegree_lt hdeg_lt] at hrev_u
    obtain ⟨q, hq⟩ :=
      (isCoprime_X_pow_of_dvd_X_pow_sub_one hg (s - 1 - g.natDegree)).dvd_of_dvd_mul_right hrev_u
    have hgrev0 : g.reverse ≠ 0 := Polynomial.reverse_eq_zero.not.mpr hg0
    have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hgrev0)
    have hq_deg : q.natDegree = 0 := by
      have h := congrArg Polynomial.natDegree hq
      rw [natDegree_reverse_of_dvd_X_pow_sub_one hg, Polynomial.natDegree_mul hg0 hq0] at h; omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg, mul_comm] at hq
    set c : F := q.coeff 0
    have h1 : g.leadingCoeff = c * g.coeff 0 := by
      simpa [Polynomial.coeff_zero_reverse] using congrArg (fun p : F[X] ↦ p.coeff 0) hq
    have h2 : g.coeff 0 = c * g.leadingCoeff := by
      have h := congrArg (fun p : F[X] ↦ p.coeff g.natDegree) hq
      rwa [Polynomial.coeff_reverse, revAt_le le_rfl, Nat.sub_self, Polynomial.coeff_C_mul] at h
    have hc0 : g.coeff 0 ≠ 0 := by
      simpa only [coeff_zero_eq_eval_zero] using eval_zero_ne_zero_of_dvd_X_pow_sub_one hg
    have hprod : (c - 1) * (c - 1) * g.coeff 0 = 0 := by
      have htwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
      calc (c - 1) * (c - 1) * g.coeff 0
          = (c * (c * g.coeff 0) - g.coeff 0) - 2 * c * g.coeff 0 + 2 * g.coeff 0 := by ring
        _ = (c * g.leadingCoeff - g.coeff 0) - 0 * c * g.coeff 0 + 0 * g.coeff 0 := by
          rw [← h1, htwo]
        _ = 0 := by rw [← h2]; ring
    have hc1 : c = 1 :=
      sub_eq_zero.mp (mul_self_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hc0))
    rw [hq, hc1, map_one, one_mul]

private lemma mem_doubleCyclicCodeOfPolys_zero_snd {F : Type*} [Field F] {m n : ℕ}
    [NeZero m] [NeZero n] {b l a : F[X]} (hb : b ∣ X ^ m - 1) (ha : a ∣ X ^ n - 1)
    (hdiv : b ∣ l * ((X ^ n - 1) / a)) {u : Fin m → F} :
    (u, 0) ∈ doubleCyclicCodeOfPolys m n b l a ↔ b ∣ codewordToPoly u := by
  rw [mem_doubleCyclicCodeOfPolys_iff]; refine ⟨?_, fun ⟨p, hp⟩ ↦ ⟨p, 0, ?_⟩⟩
  · rintro ⟨p, q, hpq⟩
    rw [doubleCodewordPolyEquiv_apply, map_zero, mkDoublePolyQuot_eq_iff, zero_sub, dvd_neg] at hpq
    simpa using dvd_add (dvd_trans hb hpq.1)
      (dvd_add (dvd_mul_left b p) (dvd_mul_of_X_pow_sub_one_dvd_mul ha hdiv hpq.2))
  · rw [doubleCodewordPolyEquiv_apply, hp, mul_comm b p, zero_mul, add_zero, zero_mul, map_zero]

private lemma doubleSndCode_doubleCyclicCodeOfPolys {F : Type*} [Field F] {m n : ℕ}
    [NeZero m] [NeZero n] (b l : F[X]) {a : F[X]} (ha : a ∣ X ^ n - 1) :
    doubleSndCode (doubleCyclicCodeOfPolys m n b l a) = cyclicCodeOfGenPoly n a := by
  ext v; rw [mem_doubleSndCode_iff, mem_cyclicCodeOfGenPoly]; refine ⟨?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · rintro ⟨u, hu⟩; obtain ⟨p, q, hpq⟩ := mem_doubleCyclicCodeOfPolys_iff.mp hu
    rw [doubleCodewordPolyEquiv_apply, mkDoublePolyQuot_eq_iff] at hpq
    simpa using dvd_add (dvd_trans ha hpq.2) (dvd_mul_left a q)
  · refine ⟨(codewordPolyEquiv F m).symm (Ideal.Quotient.mk _ (q * l)),
      mem_doubleCyclicCodeOfPolys_iff.mpr ⟨0, q, ?_⟩⟩
    rw [zero_mul, zero_add, doubleCodewordPolyEquiv_def, LinearEquiv.prodCongr_apply,
      LinearEquiv.apply_symm_apply, codewordPolyEquiv_apply, hq, mul_comm a q, mkDoublePolyQuot_def]

private lemma doubleReverse_pow_shift {R : Type*} [Semiring R] (m n t : ℕ)
    (z : (Fin m → R) × (Fin n → R)) :
    doubleReverse R m n (((doubleCyclicShiftEquiv R m n) ^ t) z) =
      doubleShiftInt R m n (-(t : ℤ)) (doubleReverse R m n z) := by
  induction t with
  | zero => simp
  | succ t iht =>
    rw [pow_succ', mul_apply_eq_comp]
    have hstep : doubleReverse R m n
        (doubleCyclicShift R m n (((doubleCyclicShiftEquiv R m n) ^ t) z)) =
        (doubleCyclicShiftEquiv R m n).symm
          (doubleReverse R m n (((doubleCyclicShiftEquiv R m n) ^ t) z)) :=
      (doubleReverse R m n).injective (by
        rw [doubleReverse_doubleReverse, ← doubleCyclicShift_doubleReverse,
          doubleReverse_doubleReverse])
    change doubleReverse R m n
      (doubleCyclicShift R m n (((doubleCyclicShiftEquiv R m n) ^ t) z)) = _
    rw [hstep, iht, doubleShiftInt_def, doubleShiftInt_def]
    change ((doubleCyclicShiftEquiv R m n)⁻¹)
      (((doubleCyclicShiftEquiv R m n) ^ (-(t : ℤ))) (doubleReverse R m n z)) = _
    rw [← mul_apply_eq_comp, ← zpow_neg_one, ← zpow_add,
      show (-1 : ℤ) + -(t : ℤ) = -((t + 1 : ℕ) : ℤ) by push_cast; ring]

private lemma symm_X_pow_smul_mkDoublePolyQuot {R : Type*} [CommRing R] {m n : ℕ}
    [NeZero m] [NeZero n] (t : ℕ) {f g : R[X]} (hf : f.natDegree < m) (hg : g.natDegree < n) :
    (doubleCodewordPolyEquiv R m n).symm ((X ^ t : R[X]) • mkDoublePolyQuot m n f g) =
      ((doubleCyclicShiftEquiv R m n) ^ t) (polyToCodeword m f, polyToCodeword n g) :=
  (doubleCodewordPolyEquiv R m n).injective (by
    rw [LinearEquiv.apply_symm_apply, doubleCodewordPolyEquiv_pow_shift,
      doubleCodewordPolyEquiv_apply, codewordToPoly_polyToCodeword_of_natDegree_lt hf,
      codewordToPoly_polyToCodeword_of_natDegree_lt hg])

/-- **Necessary and sufficient reversibility criterion** for a double cyclic code over a field `F`
of characteristic `2`: assuming `b ∣ X ^ m - 1`, `a ∣ X ^ n - 1`, `l.degree < b.degree`,
`b ∣ l * ((X ^ n - 1) / a)`, and `n - a.natDegree ≤ m - l.natDegree`, the code
`doubleCyclicCodeOfPolys m n b l a` is reversible if and only if `b = b.reverse`, `a = a.reverse`,
and `b ∣ X ^ ((m + a.natDegree) - (n + l.natDegree)) * l.reverse - l`. -/
theorem isReversibleDoubleCode_doubleCyclicCodeOfPolys_iff {F : Type*} [Field F] [CharP F 2]
    {m n : ℕ} [NeZero m] [NeZero n] {b l a : F[X]} (hb : b ∣ X ^ m - 1) (ha : a ∣ X ^ n - 1)
    (hdeg : l.degree < b.degree) (hdiv : b ∣ l * ((X ^ n - 1) / a))
    (hlen : n - a.natDegree ≤ m - l.natDegree) :
    IsReversibleDoubleCode (doubleCyclicCodeOfPolys m n b l a) ↔
      b = b.reverse ∧ a = a.reverse ∧
        b ∣ X ^ ((m + a.natDegree) - (n + l.natDegree)) * l.reverse - l := by
  have hb0 : b ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hb
  have hbm : b.natDegree ≤ m := natDegree_le_of_dvd_X_pow_sub_one hb
  have han : a.natDegree ≤ n := natDegree_le_of_dvd_X_pow_sub_one ha
  have hlm : l.natDegree < m := by
    by_cases hl0 : l = 0
    · rw [hl0, Polynomial.natDegree_zero]; exact NeZero.pos m
    · rw [Polynomial.degree_eq_natDegree hl0, Polynomial.degree_eq_natDegree hb0,
        Nat.cast_lt] at hdeg; omega
  set k : ℕ := (m + a.natDegree) - (n + l.natDegree)
  constructor
  · intro hrev
    have hb_rev : b = b.reverse :=
      eq_reverse_of_wordReverse_mem_cyclicCodeOfGenPoly hb fun u hu ↦ by
        rw [mem_cyclicCodeOfGenPoly,
          ← mem_doubleCyclicCodeOfPolys_zero_snd (n := n) hb ha hdiv] at hu ⊢
        simpa [doubleReverse_apply] using hrev (u, 0) hu
    have ha_rev : a = a.reverse :=
      eq_reverse_of_wordReverse_mem_cyclicCodeOfGenPoly ha fun v hv ↦ by
        rw [← doubleSndCode_doubleCyclicCodeOfPolys (m := m) b l ha, mem_doubleSndCode_iff] at hv ⊢
        obtain ⟨u, hu⟩ := hv; exact ⟨wordReverse F m u, hrev (u, v) hu⟩
    refine ⟨hb_rev, ha_rev, ?_⟩
    by_cases hl0 : l = 0
    · simp [hl0]
    · have han_lt : a.natDegree < n := by
        rcases eq_or_lt_of_le han with han_eq | han_lt
        · exfalso
          obtain ⟨_, hq0, hsum⟩ := div_X_pow_sub_one_props ha
          have hdiv_deg : ((X ^ n - 1) / a).natDegree = 0 := by omega
          have hc0 : ((X ^ n - 1) / a).coeff 0 ≠ 0 := fun h0 ↦
            hq0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdiv_deg, h0, map_zero])
          rw [Polynomial.eq_C_of_natDegree_eq_zero hdiv_deg, mul_comm,
            Polynomial.dvd_C_mul hc0] at hdiv
          exact not_le_of_gt hdeg (Polynomial.degree_le_of_dvd hdiv hl0)
        · exact han_lt
      have hexp : (n - 1 - a.natDegree) + k = m - 1 - l.natDegree := by omega
      let w₂ : (Fin m → F) × (Fin n → F) := (polyToCodeword m l, polyToCodeword n a)
      have hw₂_eq : doubleCodewordPolyEquiv F m n w₂ = mkDoublePolyQuot m n l a := by
        rw [doubleCodewordPolyEquiv_apply, codewordToPoly_polyToCodeword_of_natDegree_lt hlm,
          codewordToPoly_polyToCodeword_of_natDegree_lt han_lt]
      have hw₂_mem : w₂ ∈ doubleCyclicCodeOfPolys m n b l a :=
        mem_doubleCyclicCodeOfPolys_iff.mpr ⟨0, 1, by rw [hw₂_eq]; simp⟩
      have hshift_w₂ : ((doubleCyclicShiftEquiv F m n) ^ (n - 1 - a.natDegree)) w₂ ∈
          doubleCyclicCodeOfPolys m n b l a := by
        simpa [doubleShiftInt_natCast] using
          (isDoubleCyclicCode_doubleCyclicCodeOfPolys m n b l a).doubleShiftInt_mem
            ((n - 1 - a.natDegree : ℕ) : ℤ) hw₂_mem
      obtain ⟨p, q, hpq⟩ := mem_doubleCyclicCodeOfPolys_iff.mp
        (Submodule.sub_mem _ (hrev w₂ hw₂_mem) hshift_w₂)
      have hrev_eq : doubleCodewordPolyEquiv F m n (doubleReverse F m n w₂) =
          mkDoublePolyQuot m n (l.reverse * X ^ (m - 1 - l.natDegree))
            (a * X ^ (n - 1 - a.natDegree)) := by
        rw [doubleReverse_apply, doubleCodewordPolyEquiv_def, LinearEquiv.prodCongr_apply,
          codewordPolyEquiv_wordReverse_polyToCodeword hlm,
          codewordPolyEquiv_wordReverse_polyToCodeword han_lt, ← ha_rev, mkDoublePolyQuot_def]
      rw [map_sub, doubleCodewordPolyEquiv_pow_shift, hrev_eq, hw₂_eq, smul_mkDoublePolyQuot,
        ← mkDoublePolyQuot_sub,
        show a * X ^ (n - 1 - a.natDegree) - X ^ (n - 1 - a.natDegree) * a = 0 by ring,
        mkDoublePolyQuot_eq_iff, zero_sub, dvd_neg] at hpq
      have hlhs : b ∣ l.reverse * X ^ (m - 1 - l.natDegree) - X ^ (n - 1 - a.natDegree) * l := by
        simpa using dvd_add (dvd_trans hb hpq.1)
          (dvd_add (dvd_mul_left b p) (dvd_mul_of_X_pow_sub_one_dvd_mul ha hdiv hpq.2))
      rw [show l.reverse * X ^ (m - 1 - l.natDegree) - X ^ (n - 1 - a.natDegree) * l =
          X ^ (n - 1 - a.natDegree) * (X ^ k * l.reverse - l) by rw [← hexp, pow_add]; ring] at hlhs
      exact (isCoprime_X_pow_of_dvd_X_pow_sub_one hb (n - 1 - a.natDegree)).dvd_of_dvd_mul_left hlhs
  · rintro ⟨hb_rev, ha_rev, p₀, hp₀⟩
    classical
    rw [isReversibleDoubleCode_iff]
    have hle : Submodule.span F ((doubleGenSetFst m n b ∪ doubleGenSetSnd m n l a :
        Finset ((Fin m → F) × (Fin n → F))) : Set ((Fin m → F) × (Fin n → F))) ≤
        (doubleCyclicCodeOfPolys m n b l a).comap (doubleReverse F m n).toLinearMap := by
      rw [Submodule.span_le]; intro w hw; rw [Finset.mem_coe, Finset.mem_union] at hw
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_toLinearMap]
      rcases hw with hw₁ | hw₂
      · obtain ⟨i, hi, rfl⟩ := mem_doubleGenSetFst_iff.mp hw₁
        have hbm_lt : b.natDegree < m := by omega
        rw [symm_X_pow_smul_mkDoublePolyQuot i hbm_lt (by simpa using NeZero.pos n), map_zero,
          doubleReverse_pow_shift]
        refine (isDoubleCyclicCode_doubleCyclicCodeOfPolys m n b l a).doubleShiftInt_mem _ ?_
        rw [doubleReverse_apply, map_zero, mem_doubleCyclicCodeOfPolys_zero_snd hb ha hdiv,
          codewordToPoly_wordReverse, codewordToPoly_polyToCodeword_of_natDegree_lt hbm_lt,
          ← hb_rev]
        exact dvd_mul_right b _
      · obtain ⟨j, hj, rfl⟩ := mem_doubleGenSetSnd_iff.mp hw₂
        have han_lt : a.natDegree < n := by omega
        have hexp : (n - 1 - a.natDegree) + k = m - 1 - l.natDegree := by omega
        rw [symm_X_pow_smul_mkDoublePolyQuot j hlm han_lt, doubleReverse_pow_shift]
        refine (isDoubleCyclicCode_doubleCyclicCodeOfPolys m n b l a).doubleShiftInt_mem _ ?_
        refine mem_doubleCyclicCodeOfPolys_iff.mpr
          ⟨X ^ (n - 1 - a.natDegree) * p₀, X ^ (n - 1 - a.natDegree), ?_⟩
        rw [doubleReverse_apply, doubleCodewordPolyEquiv_def, LinearEquiv.prodCongr_apply,
          codewordPolyEquiv_wordReverse_polyToCodeword hlm,
          codewordPolyEquiv_wordReverse_polyToCodeword han_lt, ← ha_rev, mkDoublePolyQuot_def]
        congr 2
        · calc l.reverse * X ^ (m - 1 - l.natDegree)
              = X ^ (n - 1 - a.natDegree) * (X ^ k * l.reverse) := by rw [← hexp, pow_add]; ring
            _ = X ^ (n - 1 - a.natDegree) * (b * p₀ + l) := by rw [eq_add_of_sub_eq hp₀]
            _ = X ^ (n - 1 - a.natDegree) * p₀ * b + X ^ (n - 1 - a.natDegree) * l := by ring
        · ring
    rw [span_doubleGenSet hb ha hdiv] at hle
    exact fun w hw ↦ hle hw

end ReversibilityCriterion

/-! ### Concrete positive and negative witnesses over `ZMod 2` -/

noncomputable section ConcreteWitnesses

/-- Local primality fact for `2`, used in concrete `ZMod 2` witnesses. -/
local instance instFactPrimeTwoDouble : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Positive witness: the non-separable binary double cyclic code
`doubleCyclicCodeOfPolys 4 2 (X ^ 2 + 1) X 1` over `ZMod 2` is reversible and has dimension `4`. -/
theorem isReversibleDoubleCode_example_zmod_two_four_two :
    IsReversibleDoubleCode (doubleCyclicCodeOfPolys (R := ZMod 2) 4 2 (X ^ 2 + 1) X 1) ∧
      Module.finrank (ZMod 2) (doubleCyclicCodeOfPolys (R := ZMod 2) 4 2 (X ^ 2 + 1) X 1) = 4 ∧
      ¬ IsSeparableDoubleCode (doubleCyclicCodeOfPolys (R := ZMod 2) 4 2 (X ^ 2 + 1) X 1) := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  have hsub : (X ^ 2 + 1 : (ZMod 2)[X]) = X ^ 2 - 1 := by
    calc (X ^ 2 + 1 : (ZMod 2)[X]) = (X ^ 2 - 1) + 2 := by ring
      _ = X ^ 2 - 1 := by rw [h2, add_zero]
  have hb : (X ^ 2 + 1 : (ZMod 2)[X]) ∣ X ^ 4 - 1 :=
    ⟨X ^ 2 + 1, by
      calc (X ^ 4 - 1 : (ZMod 2)[X]) = (X ^ 2 + 1) * (X ^ 2 + 1) - 2 * (X ^ 2 + 1) := by ring
        _ = (X ^ 2 + 1) * (X ^ 2 + 1) := by rw [h2]; ring⟩
  have ha : (1 : (ZMod 2)[X]) ∣ X ^ 2 - 1 := one_dvd _
  have hb_deg : (X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 2 := by
    rw [hsub, ← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
  have hdeg : (X : (ZMod 2)[X]).degree < (X ^ 2 + 1 : (ZMod 2)[X]).degree := by
    rw [Polynomial.degree_X, Polynomial.degree_eq_natDegree (ne_zero_of_dvd_X_pow_sub_one hb),
      hb_deg]; decide
  have hdiv : (X ^ 2 + 1 : (ZMod 2)[X]) ∣ X * ((X ^ 2 - 1) / 1) := by
    rw [show ((X ^ 2 - 1 : (ZMod 2)[X]) / 1) = X ^ 2 - 1 by simp, ← hsub]; exact dvd_mul_left _ _
  have hlen : 2 - (1 : (ZMod 2)[X]).natDegree ≤ 4 - (X : (ZMod 2)[X]).natDegree := by simp
  have h1rev : (1 : (ZMod 2)[X]).reverse = 1 := by rw [← Polynomial.C_1, Polynomial.reverse_C]
  refine ⟨?_, by rw [finrank_doubleCyclicCodeOfPolys hb ha hdiv, hb_deg, Polynomial.natDegree_one],
    fun hsep ↦ ?_⟩
  · rw [isReversibleDoubleCode_doubleCyclicCodeOfPolys_iff hb ha hdeg hdiv hlen]
    refine ⟨by rw [hsub, reverse_X_pow_sub_one, CharTwo.neg_eq], h1rev.symm, ?_⟩
    simp only [Polynomial.natDegree_one, Polynomial.natDegree_X]
    have hXrev : (X : (ZMod 2)[X]).reverse = 1 := by
      rw [← mul_one (X : (ZMod 2)[X]), Polynomial.reverse_X_mul, h1rev]
    rw [show (4 + 0) - (2 + 1) = 1 from rfl, pow_one, hXrev, mul_one, sub_self]; exact dvd_zero _
  · rw [isSeparableDoubleCode_iff] at hsep
    have huv : (polyToCodeword 4 X, polyToCodeword 2 1) ∈
        doubleCyclicCodeOfPolys (R := ZMod 2) 4 2 (X ^ 2 + 1) X 1 :=
      mem_doubleCyclicCodeOfPolys_iff.mpr ⟨0, 1, by
        rw [doubleCodewordPolyEquiv_apply, codewordToPoly_polyToCodeword_of_natDegree_lt (by simp),
          codewordToPoly_polyToCodeword_of_natDegree_lt (by simp)]; simp⟩
    have hu0 : (polyToCodeword 4 X, 0) ∈
        doubleCyclicCodeOfPolys (R := ZMod 2) 4 2 (X ^ 2 + 1) X 1 :=
      (hsep ▸ Submodule.mem_prod).mpr ⟨mem_doubleFstCode_iff.mpr ⟨_, huv⟩, Submodule.zero_mem _⟩
    rw [mem_doubleCyclicCodeOfPolys_zero_snd hb ha hdiv,
      codewordToPoly_polyToCodeword_of_natDegree_lt (by simp)] at hu0
    have hle := Polynomial.natDegree_le_of_dvd hu0 Polynomial.X_ne_zero
    rw [hb_deg, Polynomial.natDegree_X] at hle; omega

/-- Negative witness: `doubleCyclicCodeOfPolys 3 3 (X ^ 2 + X + 1) 1 (X + 1)` over `ZMod 2` has
self-reciprocal block generators `b = b.reverse` and `a = a.reverse`, yet is not reversible. -/
theorem not_isReversibleDoubleCode_example_zmod_two_three_three :
    ¬ IsReversibleDoubleCode
        (doubleCyclicCodeOfPolys (R := ZMod 2) 3 3 (X ^ 2 + X + 1) 1 (X + 1)) := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  have hfac : (X ^ 2 + X + 1 : (ZMod 2)[X]) * (X + 1) = X ^ 3 - 1 := by
    calc (X ^ 2 + X + 1 : (ZMod 2)[X]) * (X + 1) = (X ^ 3 - 1) + 2 * (X ^ 2 + X + 1) := by ring
      _ = X ^ 3 - 1 := by rw [h2]; ring
  have hb : (X ^ 2 + X + 1 : (ZMod 2)[X]) ∣ X ^ 3 - 1 := ⟨X + 1, hfac.symm⟩
  have ha : (X + 1 : (ZMod 2)[X]) ∣ X ^ 3 - 1 := ⟨X ^ 2 + X + 1, by rw [← hfac, mul_comm]⟩
  have ha0 : (X + 1 : (ZMod 2)[X]) ≠ 0 := ne_zero_of_dvd_X_pow_sub_one ha
  have hb0 : (X ^ 2 + X + 1 : (ZMod 2)[X]) ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hb
  have ha_deg : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by
    rw [← Polynomial.C_1, Polynomial.natDegree_X_add_C]
  have hX3_deg : (X ^ 3 - 1 : (ZMod 2)[X]).natDegree = 3 := by
    rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
  have hb_deg : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by
    have h := congrArg Polynomial.natDegree hfac
    rw [Polynomial.natDegree_mul hb0 ha0, ha_deg, hX3_deg] at h; omega
  have hdeg : (1 : (ZMod 2)[X]).degree < (X ^ 2 + X + 1 : (ZMod 2)[X]).degree := by
    rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hb0, hb_deg]; decide
  have hdiv_eq : (X ^ 3 - 1 : (ZMod 2)[X]) / (X + 1) = X ^ 2 + X + 1 :=
    mul_left_cancel₀ ha0 (by rw [EuclideanDomain.mul_div_cancel' ha0 ha, ← hfac, mul_comm])
  have hdiv : (X ^ 2 + X + 1 : (ZMod 2)[X]) ∣ 1 * ((X ^ 3 - 1) / (X + 1)) := by
    rw [one_mul, hdiv_eq]
  have hlen : 3 - (X + 1 : (ZMod 2)[X]).natDegree ≤ 3 - (1 : (ZMod 2)[X]).natDegree := by
    rw [ha_deg, Polynomial.natDegree_one]; omega
  rw [isReversibleDoubleCode_doubleCyclicCodeOfPolys_iff hb ha hdeg hdiv hlen]
  rintro ⟨_, _, hdvd⟩
  rw [ha_deg, Polynomial.natDegree_one, show (3 + 1) - (3 + 0) = 1 from rfl, pow_one,
    show (1 : (ZMod 2)[X]).reverse = 1 by rw [← Polynomial.C_1, Polynomial.reverse_C],
    mul_one] at hdvd
  have hle := Polynomial.natDegree_le_of_dvd hdvd (fun h0 ↦ by simpa using congrArg (eval 0) h0)
  rw [hb_deg, ← Polynomial.C_1, Polynomial.natDegree_X_sub_C] at hle; omega

end ConcreteWitnesses

end CodingTheory
