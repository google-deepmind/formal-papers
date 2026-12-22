module

public import PaperLib.Combinatorics.SignedPermutation.Basic
public import Mathlib.GroupTheory.Coxeter.Matrix
public import TauCeti.GroupTheory.Coxeter.Poincare

import TauCeti.GroupTheory.Coxeter.ExchangeCondition
import TauCeti.Data.Finset.Inversions
import Mathlib.Algebra.BigOperators.Fin

/-!
# Type-$B_n$ Coxeter Structure on Signed Permutations

This module equips the hyperoctahedral group `SignedPerm n` of signed permutations of `Fin n`
with its canonical type-$B_n$ Coxeter group structure, constructed via the exchange condition
(`CoxeterSystem.ofExchange`). It defines the sign-flip generators `SignedPerm.flipGen`, adjacent
transposition generators `SignedPerm.swapGen`, and simple reflections `SignedPerm.coxeterSimple`
and `SignedPerm.coxeterSimpleRev`, proves the Davies–Morris presentation relations, establishes the
intrinsic type-$B$ inversion count `SignedPerm.invCount` and longest element
`SignedPerm.longestElement`, and identifies the Coxeter length, right descents, and Poincaré
polynomial degree of `SignedPerm n`.

## Main declarations

- `SignedPerm.flipGen`, `SignedPerm.swapGen`, `SignedPerm.coxeterSimpleRev`,
  `SignedPerm.coxeterSimple`: sign-flip generators, adjacent swaps, reversed simple reflections
  (with `0 ↦ flipGen 0`, `k + 1 ↦ swapGen k`), and Mathlib-indexed simple reflections matching
  `CoxeterMatrix.B n`.
- `SignedPerm.flipGen_mul_self`, `SignedPerm.flipGen_comm`, `SignedPerm.swapGen_mul_self`,
  `SignedPerm.swapGen_braid`, `SignedPerm.swapGen_comm`, `SignedPerm.swapGen_conj_flipGen`,
  `SignedPerm.swapGen_mul_flipGen_comm`, `SignedPerm.flipGen_zero_mul_swapGen_zero_pow_four`,
  `SignedPerm.orderOf_coxeterSimple_mul_coxeterSimple`: Davies–Morris presentation relations and
  Coxeter matrix orders.
- `SignedPerm.invCount`, `SignedPerm.invCount_eq_card_inversions_add_sum_natAbs`,
  `SignedPerm.invCount_mul_flipGen_zero`, `SignedPerm.invCount_mul_swapGen`,
  `SignedPerm.invCount_le_sq`: intrinsic type-$B$ inversion count and generator step laws.
- `SignedPerm.longestElement`, `SignedPerm.invCount_longestElement`,
  `SignedPerm.invCount_longestElement_mul`, `SignedPerm.eq_longestElement_of_invCount_eq_sq`:
  the longest element $-I \in B_n$ of length $n^2$.
- `SignedPerm.coxeterSystem`, `SignedPerm.coxeterSystemRev`, `SignedPerm.coxeterSystem_simple`,
  `SignedPerm.coxeterSystemRev_simple`, `SignedPerm.isRightDescent_coxeterSystemRev_zero_iff`,
  `SignedPerm.isRightDescent_coxeterSystemRev_succ_iff`,
  `SignedPerm.coxeterSystem_length_eq_invCount`, `SignedPerm.coxeterSystemRev_length_eq_invCount`,
  `SignedPerm.natDegree_poincarePolynomial_coxeterSystem`,
  `SignedPerm.leadingCoeff_poincarePolynomial_coxeterSystem`: type-$B_n$ Coxeter systems on
  `SignedPerm n`, descent characterizations, length formula, Poincaré polynomial degree, and
  concrete witnesses on `SignedPerm 2` and `SignedPerm 3`.

## References

* Hasan Arslan, *A combinatorial interpretation of Mahonian numbers of type B*, arXiv:2404.05099
  (2024) (source licensed under CC BY 4.0).
-/

public section

namespace SignedPerm

section Generators

variable {n : ℕ}

/-- The coordinate sign-flip generator `t_i ∈ SignedPerm n` negating coordinate `i` and fixing
all other coordinates and positions. -/
@[expose] def flipGen {n : ℕ} (i : Fin n) : SignedPerm n := ⟨1, fun k ↦ decide (k = i)⟩

lemma flipGen_def (i : Fin n) : flipGen i = ⟨1, fun k ↦ decide (k = i)⟩ := rfl

@[simp, grind =] lemma flipGen_perm (i : Fin n) : (flipGen i).perm = 1 := rfl

@[simp, grind =] lemma flipGen_sign (i k : Fin n) : (flipGen i).sign k = decide (k = i) := rfl

@[simp, grind =] lemma signedVal_flipGen (i k : Fin n) :
    (flipGen i).signedVal k = if k = i then -((k.val : ℤ) + 1) else (k.val : ℤ) + 1 := by
  rw [signedVal_def, flipGen_perm, flipGen_sign, Equiv.Perm.one_apply]
  by_cases hk : k = i <;> simp [hk]

/-- Right multiplication by `flipGen i` negates the signed value at coordinate `i` and preserves
all other coordinates. -/
lemma signedVal_mul_flipGen (w : SignedPerm n) (i k : Fin n) :
    (w * flipGen i).signedVal k = if k = i then -w.signedVal k else w.signedVal k := by
  rw [signedVal_mul, flipGen_perm, flipGen_sign, Equiv.Perm.one_apply]
  by_cases hk : k = i <;> simp [hk]

/-- Every sign-flip generator `flipGen i` is an involution. -/
@[simp, grind =] theorem flipGen_mul_self (i : Fin n) : flipGen i * flipGen i = 1 :=
  SignedPerm.ext (by simp) (funext fun k ↦ by simp)

@[simp, grind =] lemma flipGen_inv (i : Fin n) : (flipGen i)⁻¹ = flipGen i :=
  inv_eq_iff_mul_eq_one.mpr (flipGen_mul_self i)

@[simp, grind =] lemma mul_flipGen_mul_self (w : SignedPerm n) (i : Fin n) :
    w * flipGen i * flipGen i = w := by
  rw [mul_assoc, flipGen_mul_self, mul_one]

/-- No sign-flip generator equals the identity. -/
@[simp] theorem flipGen_ne_one (i : Fin n) : flipGen i ≠ 1 := fun h ↦ by
  have hs := congrArg (fun x : SignedPerm n ↦ x.sign i) h; simp at hs

/-- Distinct coordinate indices give distinct sign-flip generators. -/
theorem flipGen_injective : Function.Injective (flipGen (n := n)) := fun i j hij ↦ by
  simpa using congrArg (fun x : SignedPerm n ↦ x.sign i) hij

/-- Sign-flip generators commute pairwise. -/
theorem flipGen_comm (i j : Fin n) : flipGen i * flipGen j = flipGen j * flipGen i :=
  SignedPerm.ext (by simp) (funext fun k ↦ by simp [Bool.xor_comm])

/-- The adjacent transposition generator `s_i ∈ SignedPerm n` swapping indices `i` and `i + 1`
with all signs positive. -/
@[expose] def swapGen {n : ℕ} (i : Fin (n - 1)) : SignedPerm n :=
  ⟨Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩, fun _ ↦ false⟩

lemma swapGen_def (i : Fin (n - 1)) :
    swapGen i = ⟨Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩, fun _ ↦ false⟩ := rfl

@[simp, grind =] lemma swapGen_perm (i : Fin (n - 1)) :
    (swapGen i).perm = Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ := rfl

@[simp, grind =] lemma swapGen_sign (i : Fin (n - 1)) (k : Fin n) :
    (swapGen i).sign k = false := rfl

/-- On `Fin (m + 1)`, the underlying permutation of `swapGen i` is `Equiv.swap i.castSucc i.succ`.
-/
lemma swapGen_perm_castSucc {m : ℕ} (i : Fin m) :
    (swapGen (n := m + 1) i).perm = Equiv.swap i.castSucc i.succ := rfl

/-- Natural-number value formula for `(swapGen i).perm k`. -/
lemma val_swapGen_perm (i : Fin (n - 1)) (k : Fin n) :
    ((swapGen i).perm k : ℕ) =
      if (k : ℕ) = i then (i : ℕ) + 1
      else if (k : ℕ) = (i : ℕ) + 1 then (i : ℕ) else (k : ℕ) := by
  rw [swapGen_perm, Equiv.swap_apply_def]; split_ifs <;> simp_all [Fin.ext_iff]

/-- Right multiplication by `swapGen i` permutes signed values by `(swapGen i).perm`. -/
lemma signedVal_mul_swapGen (w : SignedPerm n) (i : Fin (n - 1)) (k : Fin n) :
    (w * swapGen i).signedVal k = w.signedVal ((swapGen i).perm k) := by
  rw [signedVal_mul, swapGen_sign]; simp

/-- Every adjacent swap generator `swapGen i` is an involution. -/
@[simp, grind =] theorem swapGen_mul_self (i : Fin (n - 1)) : swapGen i * swapGen i = 1 :=
  SignedPerm.ext (by simp [Equiv.swap_mul_self]) (funext fun k ↦ by simp)

@[simp, grind =] lemma swapGen_inv (i : Fin (n - 1)) : (swapGen i)⁻¹ = swapGen i :=
  inv_eq_iff_mul_eq_one.mpr (swapGen_mul_self i)

@[simp, grind =] lemma mul_swapGen_mul_self (w : SignedPerm n) (i : Fin (n - 1)) :
    w * swapGen i * swapGen i = w := by
  rw [mul_assoc, swapGen_mul_self, mul_one]

/-- No adjacent swap generator equals the identity. -/
@[simp] theorem swapGen_ne_one (i : Fin (n - 1)) : swapGen i ≠ 1 := fun h ↦ by
  have hp := congrArg (fun x : SignedPerm n ↦ (x.perm ⟨i.val, by omega⟩ : ℕ)) h
  simp only [swapGen_perm, Equiv.swap_apply_left, one_perm, Equiv.Perm.one_apply] at hp
  omega

/-- Distinct indices give distinct adjacent swap generators. -/
theorem swapGen_injective : Function.Injective (swapGen (n := n)) := fun i j hij ↦ by
  have hp := congrArg (fun x : SignedPerm n ↦ (x.perm ⟨i.val, by omega⟩ : ℕ)) hij
  simp only [val_swapGen_perm] at hp
  ext; split_ifs at hp <;> omega

private lemma swap_braid_aux {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) (hcb : c ≠ b) :
    Equiv.swap a b * Equiv.swap b c * Equiv.swap a b =
      Equiv.swap b c * Equiv.swap a b * Equiv.swap b c := by
  rcases eq_or_ne a c with rfl | hac
  · rw [Equiv.swap_comm b a]
  · calc Equiv.swap a b * Equiv.swap b c * Equiv.swap a b
        = Equiv.swap b a * Equiv.swap c b * Equiv.swap b a := by
          rw [Equiv.swap_comm a b, Equiv.swap_comm b c]
      _ = Equiv.swap a c := Equiv.swap_mul_swap_mul_swap hcb (Ne.symm hac)
      _ = Equiv.swap c a := Equiv.swap_comm a c
      _ = Equiv.swap b c * Equiv.swap a b * Equiv.swap b c :=
          (Equiv.swap_mul_swap_mul_swap hab hac).symm

/-- Adjacent swap generators at neighbouring indices satisfy the type-$A$ braid relation. -/
theorem swapGen_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    swapGen i * swapGen j * swapGen i = swapGen j * swapGen i * swapGen j := by
  suffices hfwd : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      swapGen i * swapGen j * swapGen i = swapGen j * swapGen i * swapGen j by
    rcases h with h | h <;> [exact hfwd h; exact (hfwd h).symm]
  intro i j h
  refine SignedPerm.ext ?_ (funext fun k ↦ by simp)
  simp only [mul_perm, swapGen_perm]
  have hjb : (⟨j.val, by omega⟩ : Fin n) = ⟨i.val + 1, by omega⟩ := Fin.ext h.symm
  rw [hjb]
  exact swap_braid_aux (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega)

/-- Adjacent swap generators at distance at least two commute. -/
theorem swapGen_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    swapGen i * swapGen j = swapGen j * swapGen i := by
  refine SignedPerm.ext ?_ (funext fun k ↦ by simp)
  ext k
  simp only [mul_perm, Equiv.Perm.coe_mul, Function.comp_apply, val_swapGen_perm]
  rcases h with h | h <;> split_ifs <;> omega

/-- Conjugating a sign flip `flipGen j` by an adjacent swap `swapGen i` moves the flipped
coordinate along `(swapGen i).perm`. -/
theorem swapGen_conj_flipGen (i : Fin (n - 1)) (j : Fin n) :
    swapGen i * flipGen j * swapGen i = flipGen ((swapGen i).perm j) := by
  refine SignedPerm.ext ?_ (funext fun k ↦ ?_)
  · simp [mul_assoc, Equiv.swap_mul_self]
  · simp only [mul_sign, flipGen_perm, flipGen_sign, swapGen_sign,
      Bool.xor_false, Bool.false_xor, decide_eq_decide]
    rw [swapGen_perm, Equiv.swap_apply_eq_iff]

/-- An adjacent swap `swapGen i` commutes with every sign flip `flipGen j` outside `{i, i + 1}`.
-/
theorem swapGen_mul_flipGen_comm {i : Fin (n - 1)} {j : Fin n}
    (h : (j : ℕ) ≠ i ∧ (j : ℕ) ≠ (i : ℕ) + 1) :
    swapGen i * flipGen j = flipGen j * swapGen i := by
  have hfix : (swapGen i).perm j = j := by
    ext; rw [val_swapGen_perm]
    split_ifs with h1 h2
    · exact absurd h1 h.1
    · exact absurd h2 h.2
    · rfl
  have hconj := swapGen_conj_flipGen i j
  rw [hfix] at hconj
  calc swapGen i * flipGen j = (swapGen i * flipGen j * swapGen i) * swapGen i := by
        simp [mul_assoc]
    _ = flipGen j * swapGen i := by rw [hconj]

/-- In `SignedPerm (n + 2)`, the product `flipGen 0 * swapGen 0` satisfies the type-$B$ Coxeter
relation of order `4`. -/
theorem flipGen_zero_mul_swapGen_zero_pow_four (n : ℕ) :
    (flipGen (0 : Fin (n + 2)) * swapGen (n := n + 2) (0 : Fin (n + 1))) ^ 4 = 1 := by
  let f0 : SignedPerm (n + 2) := flipGen 0
  let s0 : SignedPerm (n + 2) := swapGen (n := n + 2) (0 : Fin (n + 1))
  have hs0_0 : s0.perm 0 = 1 := Fin.ext (by simp [s0])
  have hs0_1 : s0.perm 1 = 0 := Fin.ext (by simp [s0])
  have hs0_ge : ∀ x : Fin (n + 2), x ≠ 0 → x ≠ 1 → s0.perm x = x := fun x hx0 hx1 ↦ by
    ext
    simp only [s0, val_swapGen_perm, Fin.val_zero]
    by_cases h1 : x.val = 0
    · exact absurd (Fin.ext h1) hx0
    · by_cases h2 : x.val = 1
      · exact absurd (Fin.ext h2) hx1
      · simp [h1, h2]
  have hstep : ∀ (w : SignedPerm (n + 2)) (x : Fin (n + 2)),
      (w * (f0 * s0)).signedVal x =
        if x = 0 then w.signedVal 1 else if x = 1 then -w.signedVal 0 else w.signedVal x := by
    intro w x
    rw [← mul_assoc, signedVal_mul_swapGen, signedVal_mul_flipGen]
    rcases (show x = 0 ∨ x = 1 ∨ (x ≠ 0 ∧ x ≠ 1) by omega) with rfl | rfl | ⟨hx0, hx1⟩
    · change (if s0.perm 0 = 0 then -w.signedVal (s0.perm 0) else w.signedVal (s0.perm 0)) = _
      rw [hs0_0]; simp
    · change (if s0.perm 1 = 0 then -w.signedVal (s0.perm 1) else w.signedVal (s0.perm 1)) = _
      rw [hs0_1]; simp
    · change (if s0.perm x = 0 then -w.signedVal (s0.perm x) else w.signedVal (s0.perm x)) = _
      rw [hs0_ge x hx0 hx1, ite_eq_right hx0, ite_eq_right hx0, ite_eq_right hx1]
  refine eq_one_of_forall_signedVal fun k ↦ ?_
  have hpow4 : (f0 * s0) ^ 4 = 1 * (f0 * s0) * (f0 * s0) * (f0 * s0) * (f0 * s0) := by
    simp only [pow_succ, pow_zero]
  change ((f0 * s0) ^ 4).signedVal k = _
  rw [hpow4]
  simp only [hstep, signedVal_one]
  rcases (show k.val = 0 ∨ k.val = 1 ∨ 2 ≤ k.val by omega) with hk | hk | hk
  · have : k = 0 := Fin.ext hk; subst this; simp
  · have : k = 1 := Fin.ext hk; subst this; simp
  · have hk0 : k ≠ 0 := fun h ↦ by simp [h] at hk
    have hk1 : k ≠ 1 := fun h ↦ by simp [h] at hk
    simp [hk0, hk1]

/-- In `SignedPerm (n + 2)`, the product `flipGen 0 * swapGen 0` has exact order `4`. -/
theorem orderOf_flipGen_zero_mul_swapGen_zero (n : ℕ) :
    orderOf (flipGen (0 : Fin (n + 2)) * swapGen (n := n + 2) (0 : Fin (n + 1))) = 4 := by
  let x : SignedPerm (n + 2) := flipGen 0 * swapGen (n := n + 2) (0 : Fin (n + 1))
  have hx4 : x ^ 4 = 1 := flipGen_zero_mul_swapGen_zero_pow_four n
  have hdvd : orderOf x ∣ 4 := orderOf_dvd_of_pow_eq_one hx4
  have hpos : 0 < orderOf x :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by omega, hx4⟩)
  have hx2 : x ^ 2 ≠ 1 := fun h ↦ by
    have hs := congrArg (fun w : SignedPerm (n + 2) ↦ w.signedVal 0) h
    have hperm : x.perm 0 = 1 := Fin.ext (by simp [x])
    have hx1 : x.signedVal 1 = -1 := by
      have hp1 : (swapGen (n := n + 2) (0 : Fin (n + 1))).perm 1 = 0 := Fin.ext (by simp)
      simp [x, signedVal_mul_swapGen]
    have hsign : x.sign 0 = false := by simp [x]
    rw [pow_two, signedVal_mul, hperm, hsign] at hs
    simp [hx1] at hs
  have hle : orderOf x ≤ 4 := Nat.le_of_dvd (by omega) hdvd
  rcases (by omega : orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 3 ∨ orderOf x = 4) with
    h | h | h | h
  · exact absurd (orderOf_dvd_iff_pow_eq_one.mp (h ▸ one_dvd 2)) hx2
  · exact absurd (orderOf_dvd_iff_pow_eq_one.mp (by rw [h])) hx2
  · rw [h] at hdvd; exact absurd hdvd (by decide)
  · exact h

/-- Reversed-index simple reflections of `SignedPerm n`: index `0` is `flipGen 0` and index
`k + 1` is `swapGen k`. -/
@[expose] def coxeterSimpleRev {n : ℕ} (i : Fin n) : SignedPerm n :=
  match n, i with
  | 0, i => i.elim0
  | m + 1, i => Fin.cases (flipGen 0) (fun k : Fin m ↦ swapGen (n := m + 1) k) i

lemma coxeterSimpleRev_def {m : ℕ} (i : Fin (m + 1)) :
    coxeterSimpleRev i = Fin.cases (flipGen 0) (fun k : Fin m ↦ swapGen (n := m + 1) k) i := rfl

@[simp, grind =] lemma coxeterSimpleRev_zero (m : ℕ) :
    coxeterSimpleRev (0 : Fin (m + 1)) = flipGen 0 := rfl

@[simp, grind =] lemma coxeterSimpleRev_succ {m : ℕ} (i : Fin m) :
    coxeterSimpleRev i.succ = swapGen (n := m + 1) i := rfl

/-- Every reversed simple reflection `coxeterSimpleRev i` is an involution. -/
@[simp, grind =] theorem coxeterSimpleRev_mul_self (i : Fin n) :
    coxeterSimpleRev i * coxeterSimpleRev i = 1 := by
  cases n with
  | zero => exact i.elim0
  | succ m => cases i using Fin.cases <;> simp

@[simp, grind =] lemma coxeterSimpleRev_inv (i : Fin n) :
    (coxeterSimpleRev i)⁻¹ = coxeterSimpleRev i :=
  inv_eq_iff_mul_eq_one.mpr (coxeterSimpleRev_mul_self i)

@[simp, grind =] lemma mul_coxeterSimpleRev_mul_self (w : SignedPerm n) (i : Fin n) :
    w * coxeterSimpleRev i * coxeterSimpleRev i = w := by
  rw [mul_assoc, coxeterSimpleRev_mul_self, mul_one]

/-- No reversed simple reflection equals the identity. -/
@[simp] theorem coxeterSimpleRev_ne_one (i : Fin n) : coxeterSimpleRev i ≠ 1 := by
  cases n with
  | zero => exact i.elim0
  | succ m => cases i using Fin.cases <;> simp

/-- Distinct indices give distinct reversed simple reflections. -/
theorem coxeterSimpleRev_injective : Function.Injective (coxeterSimpleRev (n := n)) := by
  cases n with
  | zero => intro i; exact i.elim0
  | succ m =>
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · exfalso; rename_i k
      have hp := congrArg (fun x : SignedPerm (m + 1) ↦ (x.perm ⟨k.val, by omega⟩ : ℕ)) hij
      simp only [coxeterSimpleRev_zero, coxeterSimpleRev_succ, flipGen_perm, Equiv.Perm.one_apply,
        val_swapGen_perm, ↓reduceIte] at hp; omega
    · exfalso; rename_i k
      have hp := congrArg (fun x : SignedPerm (m + 1) ↦ (x.perm ⟨k.val, by omega⟩ : ℕ)) hij
      simp only [coxeterSimpleRev_succ, coxeterSimpleRev_zero, flipGen_perm, Equiv.Perm.one_apply,
        val_swapGen_perm, ↓reduceIte] at hp; omega
    · congr 1; exact swapGen_injective (by simpa using hij)

/-- The simple reflections of `SignedPerm n` indexed to match `CoxeterMatrix.B n`:
`coxeterSimple i = coxeterSimpleRev i.rev`, so `n - 1 ↦ flipGen 0` and
`i < n - 1 ↦ swapGen i.rev`. -/
@[expose] def coxeterSimple {n : ℕ} (i : Fin n) : SignedPerm n := coxeterSimpleRev i.rev

lemma coxeterSimple_def (i : Fin n) : coxeterSimple i = coxeterSimpleRev i.rev := rfl

@[simp, grind =] lemma coxeterSimple_rev (i : Fin n) :
    coxeterSimple i.rev = coxeterSimpleRev i := by simp [coxeterSimple_def]

@[simp, grind =] lemma coxeterSimple_last (m : ℕ) :
    coxeterSimple (Fin.last m) = flipGen 0 := by simp [coxeterSimple_def]

@[simp, grind =] lemma coxeterSimple_castSucc {m : ℕ} (i : Fin m) :
    coxeterSimple i.castSucc = swapGen (n := m + 1) i.rev := by
  rw [coxeterSimple_def, Fin.rev_castSucc, coxeterSimpleRev_succ]

/-- Every simple reflection `coxeterSimple i` is an involution. -/
@[simp, grind =] theorem coxeterSimple_mul_self (i : Fin n) :
    coxeterSimple i * coxeterSimple i = 1 := by simp [coxeterSimple_def]

@[simp, grind =] lemma coxeterSimple_inv (i : Fin n) :
    (coxeterSimple i)⁻¹ = coxeterSimple i :=
  inv_eq_iff_mul_eq_one.mpr (coxeterSimple_mul_self i)

@[simp, grind =] lemma mul_coxeterSimple_mul_self (w : SignedPerm n) (i : Fin n) :
    w * coxeterSimple i * coxeterSimple i = w := by
  rw [mul_assoc, coxeterSimple_mul_self, mul_one]

/-- No simple reflection equals the identity. -/
@[simp] theorem coxeterSimple_ne_one (i : Fin n) : coxeterSimple i ≠ 1 := by
  simp [coxeterSimple_def]

/-- Distinct indices give distinct simple reflections. -/
theorem coxeterSimple_injective : Function.Injective (coxeterSimple (n := n)) :=
  fun _ _ h ↦ Fin.rev_injective (coxeterSimpleRev_injective h)

private lemma orderOf_involution_mul_comm {G : Type*} [Group G] {a b : G}
    (ha : a * a = 1) (hb : b * b = 1) (hcomm : a * b = b * a) (hne : a * b ≠ 1) :
    orderOf (a * b) = 2 := by
  refine orderOf_eq_prime ?_ hne
  calc (a * b) ^ 2 = a * (b * a) * b := by rw [pow_two]; simp only [mul_assoc]
    _ = (a * a) * (b * b) := by rw [← hcomm]; simp only [mul_assoc]
    _ = 1 := by rw [ha, hb, mul_one]

private lemma orderOf_involution_mul_braid {G : Type*} [Group G] {a b : G}
    (ha : a * a = 1) (hb : b * b = 1) (hbraid : a * b * a = b * a * b) (hne : a * b ≠ 1) :
    orderOf (a * b) = 3 := by
  refine orderOf_eq_prime ?_ hne
  calc (a * b) ^ 3 = (a * b * a) * (b * a * b) := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = (a * b * a) * (a * b * a) := by rw [hbraid]
    _ = a * b * ((a * a) * (b * a)) := by simp only [mul_assoc]
    _ = a * (b * b) * a := by rw [ha, one_mul]; simp only [mul_assoc]
    _ = 1 := by rw [hb, mul_one, ha]

private lemma coxeterMatrixB_succ_apply {m : ℕ} (i j : Fin (m + 1)) :
    CoxeterMatrix.B (m + 1) i j =
      if i = j then 1
      else if i.val = m ∧ j.val + 1 = m ∨ j.val = m ∧ i.val + 1 = m then 4
      else if j.val + 1 = i.val ∨ i.val + 1 = j.val then 3 else 2 := by
  change (if i = j then 1
    else if (i : ℕ) = m + 1 - 1 ∧ (j : ℕ) = m + 1 - 2 ∨
      (j : ℕ) = m + 1 - 1 ∧ (i : ℕ) = m + 1 - 2 then 4
    else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2) = _
  by_cases hij : i = j
  · simp [hij]
  rw [ite_eq_right hij, ite_eq_right hij]
  rcases m with _ | m'
  · exact absurd (Fin.ext (by omega)) hij
  have heq : ((i : ℕ) = m' + 1 + 1 - 1 ∧ (j : ℕ) = m' + 1 + 1 - 2 ∨
      (j : ℕ) = m' + 1 + 1 - 1 ∧ (i : ℕ) = m' + 1 + 1 - 2) ↔
      (i.val = m' + 1 ∧ j.val + 1 = m' + 1 ∨ j.val = m' + 1 ∧ i.val + 1 = m' + 1) := by omega
  simp only [heq]

private lemma orderOf_coxeterSimpleRev_zero_succ {m : ℕ} (k : Fin m) :
    orderOf (coxeterSimpleRev (0 : Fin (m + 1)) * coxeterSimpleRev k.succ) =
      CoxeterMatrix.B (m + 1) (0 : Fin (m + 1)).rev k.succ.rev := by
  rw [coxeterMatrixB_succ_apply, coxeterSimpleRev_zero, coxeterSimpleRev_succ]
  have hrev_ne : (0 : Fin (m + 1)).rev ≠ k.succ.rev :=
    fun h ↦ absurd (Fin.rev_injective h) (Fin.succ_ne_zero k).symm
  have hklt := k.isLt
  have h0v : (0 : Fin (m + 1)).rev.val = m := by simp
  have hkv : k.succ.rev.val = m - (k.val + 1) := by simp
  rw [ite_eq_right hrev_ne]
  by_cases hk0 : k.val = 0
  · rcases m with _ | m'
    · exact k.elim0
    · obtain rfl : k = 0 := Fin.ext hk0
      rw [ite_eq_left (Or.inl ⟨h0v, by omega⟩)]
      exact orderOf_flipGen_zero_mul_swapGen_zero m'
  · rw [ite_eq_right (by rw [h0v, hkv]; omega), ite_eq_right (by rw [h0v, hkv]; omega)]
    refine orderOf_involution_mul_comm (flipGen_mul_self 0)
      (swapGen_mul_self (n := m + 1) k) ?_ ?_
    · exact (swapGen_mul_flipGen_comm (n := m + 1) (i := k)
        (j := (0 : Fin (m + 1))) ⟨by simp; omega, by simp⟩).symm
    · intro h
      have hp := congrArg (fun x : SignedPerm (m + 1) ↦ (x.perm ⟨k.val, by omega⟩ : ℕ)) h
      simp only [mul_perm, flipGen_perm, one_mul, one_perm, Equiv.Perm.one_apply,
        val_swapGen_perm, ↓reduceIte] at hp
      omega

/-- The product `coxeterSimpleRev i * coxeterSimpleRev j` has order equal to the corresponding
entry of `(CoxeterMatrix.B n).reindex Fin.revPerm`. -/
theorem orderOf_coxeterSimpleRev_mul_coxeterSimpleRev (i j : Fin n) :
    orderOf (coxeterSimpleRev i * coxeterSimpleRev j) =
      (CoxeterMatrix.B n).reindex Fin.revPerm i j := by
  simp only [CoxeterMatrix.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply]
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rcases eq_or_ne i j with rfl | hij
    · simp
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ k => exact orderOf_coxeterSimpleRev_zero_succ k
    | succ a =>
      cases j using Fin.cases with
      | zero =>
        have hinv : (coxeterSimpleRev a.succ * coxeterSimpleRev 0)⁻¹ =
            coxeterSimpleRev 0 * coxeterSimpleRev a.succ := by
          rw [mul_inv_rev, coxeterSimpleRev_inv, coxeterSimpleRev_inv]
        rw [← orderOf_inv, hinv, CoxeterMatrix.symmetric]
        exact orderOf_coxeterSimpleRev_zero_succ a
      | succ b =>
        rw [coxeterMatrixB_succ_apply, coxeterSimpleRev_succ, coxeterSimpleRev_succ]
        have hrev_ne : a.succ.rev ≠ b.succ.rev := fun h ↦ hij (Fin.rev_injective h)
        have hab : a ≠ b := fun h ↦ hij (congrArg Fin.succ h)
        have hne_prod : swapGen (n := m + 1) a * swapGen (n := m + 1) b ≠ 1 := fun h ↦
          hab (swapGen_injective ((mul_eq_one_iff_eq_inv.mp h).trans (swapGen_inv (n := m + 1) b)))
        have halt := a.isLt; have hblt := b.isLt
        have hav : a.succ.rev.val = m - (a.val + 1) := by simp
        have hbv : b.succ.rev.val = m - (b.val + 1) := by simp
        rw [ite_eq_right hrev_ne, ite_eq_right (by rw [hav, hbv]; omega)]
        by_cases hadj : (a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a
        · rw [ite_eq_left (by rw [hav, hbv]; omega)]
          exact orderOf_involution_mul_braid (swapGen_mul_self (n := m + 1) a)
            (swapGen_mul_self (n := m + 1) b) (swapGen_braid hadj) hne_prod
        · have h2 : (a : ℕ) + 2 ≤ b ∨ (b : ℕ) + 2 ≤ a := by
            have hne_val : (a : ℕ) ≠ b := fun hv ↦ hab (Fin.ext hv); omega
          rw [ite_eq_right (by rw [hav, hbv]; omega)]
          exact orderOf_involution_mul_comm (swapGen_mul_self (n := m + 1) a)
            (swapGen_mul_self (n := m + 1) b) (swapGen_comm h2) hne_prod

/-- The product `coxeterSimple i * coxeterSimple j` has order equal to `CoxeterMatrix.B n i j`.
-/
theorem orderOf_coxeterSimple_mul_coxeterSimple (i j : Fin n) :
    orderOf (coxeterSimple i * coxeterSimple j) = CoxeterMatrix.B n i j := by
  have h := orderOf_coxeterSimpleRev_mul_coxeterSimpleRev i.rev j.rev
  simp only [CoxeterMatrix.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply, Fin.rev_rev,
    coxeterSimple_def] at h ⊢
  exact h

end Generators

section InversionCount

variable {n : ℕ}

/-- Intrinsic type-$B$ inversion count of `w : SignedPerm n`: the number of pairs `(i, j)` with
`i < j` and `w.signedVal j < w.signedVal i`, plus the number of pairs `(i, j)` with `i ≤ j` and
`w.signedVal i + w.signedVal j < 0`. -/
@[expose] def invCount {n : ℕ} (w : SignedPerm n) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ w.signedVal p.2 < w.signedVal p.1).card +
    (Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 ≤ p.2 ∧ w.signedVal p.1 + w.signedVal p.2 < 0).card

lemma invCount_def (w : SignedPerm n) :
    w.invCount =
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ w.signedVal p.2 < w.signedVal p.1).card +
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 ≤ p.2 ∧ w.signedVal p.1 + w.signedVal p.2 < 0).card := rfl

/-- The identity signed permutation has inversion count `0`. -/
@[simp, grind =] theorem invCount_one (n : ℕ) : (1 : SignedPerm n).invCount = 0 := by
  rw [invCount_def, ← Finset.inversions_univ,
    Finset.inversions_eq_empty_of_monotone (fun a b hab ↦ by
      have : a.val ≤ b.val := hab; simp only [signedVal_one]; omega)]
  have h2 : (Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 ≤ p.2 ∧ (1 : SignedPerm n).signedVal p.1 + (1 : SignedPerm n).signedVal p.2 < 0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; rintro p - ⟨_, hp⟩; simp only [signedVal_one] at hp; omega
  rw [h2, Finset.card_empty]

private lemma perm_eq_one_of_strictMono {σ : Equiv.Perm (Fin n)} (h : StrictMono σ) : σ = 1 := by
  have hle : ∀ (σ' : Equiv.Perm (Fin n)), StrictMono σ' → ∀ i : Fin n, i ≤ σ' i := by
    intro σ' h' i
    induction hi : i.val using Nat.strong_induction_on generalizing i with
    | _ k ih =>
      rcases k with _ | k
      · rw [Fin.le_def, hi]; exact Nat.zero_le _
      · have h1 : (⟨k, by omega⟩ : Fin n) ≤ σ' ⟨k, by omega⟩ :=
          ih k (Nat.lt_succ_self k) ⟨k, by omega⟩ rfl
        have h2 : σ' ⟨k, by omega⟩ < σ' i := h' (Fin.lt_def.mpr (by simp [hi]))
        exact Fin.le_def.mpr (by
          have : k ≤ (σ' ⟨k, by omega⟩).val := h1
          have : (σ' ⟨k, by omega⟩).val < (σ' i).val := h2
          omega)
  have hinv : StrictMono (σ⁻¹ : Equiv.Perm (Fin n)) := fun a b hab ↦ by
    by_contra hnot
    have hle' := h.monotone (not_lt.mp hnot)
    have ha : σ (σ⁻¹ a) = a := by rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    have hb : σ (σ⁻¹ b) = b := by rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    rw [ha, hb] at hle'
    exact absurd hab (not_lt.mpr hle')
  ext i
  exact le_antisymm (by simpa using hle σ⁻¹ hinv (σ i)) (hle σ h i)

/-- A signed permutation has inversion count `0` if and only if it is the identity `1`. -/
@[simp, grind =] theorem invCount_eq_zero_iff (w : SignedPerm n) : w.invCount = 0 ↔ w = 1 := by
  refine ⟨fun h ↦ eq_one_of_forall_signedVal fun k ↦ ?_, fun h ↦ h ▸ invCount_one n⟩
  rw [invCount_def, Nat.add_eq_zero_iff, Finset.card_eq_zero, Finset.card_eq_zero] at h
  have hpos : ∀ i : Fin n, 0 < w.signedVal i := fun i ↦ by
    by_contra hle
    have hnz := w.signedVal_ne_zero i
    have hmem : (i, i) ∈ Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 ≤ p.2 ∧ w.signedVal p.1 + w.signedVal p.2 < 0 :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, le_rfl, show w.signedVal i + w.signedVal i < 0 by omega⟩
    rw [h.2] at hmem; simp at hmem
  have hmono : StrictMono w.perm := fun i j hij ↦ by
    have hinv : ¬ w.signedVal j < w.signedVal i := fun hlt ↦ by
      have hmem : (i, j) ∈ Finset.univ.filter fun p : Fin n × Fin n ↦
          p.1 < p.2 ∧ w.signedVal p.2 < w.signedVal p.1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hlt⟩
      rw [h.1] at hmem; simp at hmem
    have hpi := hpos i; have hpj := hpos j
    have hi : w.sign i = false := Bool.eq_false_iff.mpr fun ht ↦ by
      have := (w.isNegative_iff_signedVal_lt_zero i).mp ht; omega
    have hj : w.sign j = false := Bool.eq_false_iff.mpr fun ht ↦ by
      have := (w.isNegative_iff_signedVal_lt_zero j).mp ht; omega
    have hne : w.perm i ≠ w.perm j := fun he ↦ hij.ne (w.perm.injective he)
    simp only [signedVal_def, hi, hj, Bool.false_eq_true, ↓reduceIte, one_mul] at hinv
    exact Fin.lt_def.mpr (by omega)
  have hperm1 : w.perm = 1 := perm_eq_one_of_strictMono hmono
  have hkpos := hpos k
  have hks : w.sign k = false := Bool.eq_false_iff.mpr fun ht ↦ by
    have := (w.isNegative_iff_signedVal_lt_zero k).mp ht; omega
  simp [signedVal_def, hks, hperm1]

/-- Decomposition of `w.invCount` as the signed-value inversion count plus the sum of absolute
values of the negative entries. -/
theorem invCount_eq_card_inversions_add_sum_natAbs (w : SignedPerm n) :
    w.invCount =
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ w.signedVal p.2 < w.signedVal p.1).card +
      ∑ k ∈ Finset.univ.filter w.IsNegative, (w.signedVal k).natAbs := by
  rw [invCount_def]; congr 1
  let S : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≤ p.2 ∧ w.signedVal p.1 + w.signedVal p.2 < 0
  let dom : Fin n × Fin n → Fin n := fun p ↦ if w.perm p.1 ≤ w.perm p.2 then p.2 else p.1
  have hmem : ∀ p ∈ S, dom p ∈ Finset.univ.filter w.IsNegative := by
    rintro ⟨i, j⟩ hp
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      w.isNegative_iff_signedVal_lt_zero, dom]
    split_ifs with hle
    · rcases eq_or_ne i j with rfl | hne
      · omega
      · have hlt : (w.signedVal i).natAbs < (w.signedVal j).natAbs := by
          simp only [natAbs_signedVal]
          exact Nat.succ_lt_succ (lt_of_le_of_ne hle fun h ↦ hne (w.perm.injective (Fin.ext h)))
        omega
    · have hlt : (w.signedVal j).natAbs < (w.signedVal i).natAbs := by
        simp only [natAbs_signedVal]; exact Nat.succ_lt_succ (lt_of_not_ge hle)
      omega
  rw [show (Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 ≤ p.2 ∧ w.signedVal p.1 + w.signedVal p.2 < 0) = S from rfl,
    Finset.card_eq_sum_card_fiberwise hmem]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, w.isNegative_iff_signedVal_lt_zero] at hk
  let T : Finset (Fin n) := Finset.univ.filter fun b : Fin n ↦ w.perm b ≤ w.perm k
  have hfiber : (S.filter fun p ↦ dom p = k).card = T.card := by
    refine (Finset.card_bij (fun b _ ↦ if b ≤ k then (b, k) else (k, b)) ?_ ?_ ?_).symm
    · intro b hb
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      simp only [Finset.mem_filter, S, Finset.mem_univ, true_and]
      have hsum : w.signedVal b + w.signedVal k < 0 := by
        have hnat : (w.signedVal b).natAbs ≤ (w.signedVal k).natAbs := by
          simp only [natAbs_signedVal]; exact Nat.succ_le_succ hb
        rcases eq_or_ne b k with rfl | hne
        · omega
        · have hne_abs : (w.signedVal b).natAbs ≠ (w.signedVal k).natAbs := by
            simp only [natAbs_signedVal]
            exact fun h ↦ hne (w.perm.injective (Fin.ext (Nat.succ.inj h)))
          omega
      split_ifs with hbk
      · refine ⟨⟨hbk, hsum⟩, ?_⟩; simp only [dom, hb, ↓reduceIte]
      · refine ⟨⟨(lt_of_not_ge hbk).le, by rw [add_comm]; exact hsum⟩, ?_⟩
        have hne : b ≠ k := fun h ↦ hbk (h ▸ le_rfl)
        have hnot : ¬ w.perm k ≤ w.perm b := fun h ↦ hne (w.perm.injective (le_antisymm hb h))
        simp only [dom, hnot, ↓reduceIte]
    · intro b₁ _ b₂ _ he
      split_ifs at he with h1 h2 h2 <;> simp only [Prod.mk.injEq] at he
      · exact he.1
      · obtain ⟨rfl, rfl⟩ := he; exact absurd h1 h2
      · obtain ⟨rfl, rfl⟩ := he; exact absurd h2 h1
      · exact he.2
    · rintro ⟨i, j⟩ hij
      simp only [Finset.mem_filter, S, Finset.mem_univ, true_and, dom] at hij
      rcases hij with ⟨⟨hij_le, _⟩, hdom⟩
      split_ifs at hdom with hp
      · subst hdom; exact ⟨i, by simp [T, hp], by simp [hij_le]⟩
      · subst hdom
        have hlt : i < j := lt_of_le_of_ne hij_le fun h ↦ hp (h ▸ le_rfl)
        exact ⟨j, by simp [T, (lt_of_not_ge hp).le], by simp [hlt.not_ge]⟩
  rw [hfiber]
  have hTeq : T.card = (Finset.univ.filter fun m : Fin n ↦ m ≤ w.perm k).card :=
    Finset.card_equiv w.perm (t := Finset.univ.filter fun m : Fin n ↦ m ≤ w.perm k)
      (fun b ↦ by simp [T])
  rw [hTeq, natAbs_signedVal]
  have hfilt : (Finset.univ.filter fun m : Fin n ↦ m ≤ w.perm k) =
      Finset.univ.filter fun m : Fin n ↦ m.val < (w.perm k).val + 1 := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Nat.lt_succ_iff]
  rw [hfilt, Fin.card_filter_val_lt, Nat.min_eq_right (w.perm k).isLt]

/-- Right-multiplying `w : SignedPerm (m + 1)` by `flipGen 0` decreases `invCount` by `1` when
coordinate `0` is negative and increases it by `1` otherwise. -/
theorem invCount_mul_flipGen_zero {m : ℕ} (w : SignedPerm (m + 1)) :
    (w * flipGen 0).invCount = if w.IsNegative 0 then w.invCount - 1 else w.invCount + 1 := by
  let u := w * flipGen 0
  have hu_val : ∀ k : Fin (m + 1), u.signedVal k =
      if k = 0 then -w.signedVal k else w.signedVal k := signedVal_mul_flipGen w 0
  have hcardA : ∀ v : SignedPerm (m + 1),
      (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) ↦
        p.1 < p.2 ∧ v.signedVal p.2 < v.signedVal p.1).card =
      (∑ j : Fin m, if v.signedVal j.succ < v.signedVal 0 then 1 else 0) +
      ∑ i : Fin m, ∑ j : Fin (m + 1),
        if i.succ < j ∧ v.signedVal j < v.signedVal i.succ then 1 else 0 := fun v ↦ by
    rw [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_succ]
    congr 1; rw [Fin.sum_univ_succ]; simp [Fin.succ_pos]
  have hcardB : ∀ v : SignedPerm (m + 1),
      (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) ↦
        p.1 ≤ p.2 ∧ v.signedVal p.1 + v.signedVal p.2 < 0).card =
      (if v.IsNegative 0 then 1 else 0) +
      (∑ j : Fin m, if v.signedVal 0 + v.signedVal j.succ < 0 then 1 else 0) +
      ∑ i : Fin m, ∑ j : Fin (m + 1),
        if i.succ ≤ j ∧ v.signedVal i.succ + v.signedVal j < 0 then 1 else 0 := fun v ↦ by
    rw [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [le_rfl, true_and, Fin.zero_le, v.isNegative_iff_signedVal_lt_zero]
    have hdiag : (if v.signedVal 0 + v.signedVal 0 < 0 then (1 : ℕ) else 0) =
        if v.signedVal 0 < 0 then 1 else 0 := by split_ifs <;> omega
    rw [hdiag, add_assoc]
  have hrow0 : (∑ j : Fin m, if u.signedVal j.succ < u.signedVal 0 then 1 else 0) +
      (∑ j : Fin m, if u.signedVal 0 + u.signedVal j.succ < 0 then 1 else 0) =
      (∑ j : Fin m, if w.signedVal j.succ < w.signedVal 0 then 1 else 0) +
      (∑ j : Fin m, if w.signedVal 0 + w.signedVal j.succ < 0 then 1 else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hu_val j.succ, hu_val 0, ite_eq_right (Fin.succ_ne_zero j), ite_eq_left rfl]
    split_ifs <;> omega
  have htailA : (∑ i : Fin m, ∑ j : Fin (m + 1),
      if i.succ < j ∧ u.signedVal j < u.signedVal i.succ then 1 else 0) =
      ∑ i : Fin m, ∑ j : Fin (m + 1),
        if i.succ < j ∧ w.signedVal j < w.signedVal i.succ then 1 else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : i.succ < j
    · have hj0 : j ≠ 0 := fun h ↦ by subst h; exact Fin.not_lt_zero _ hj
      rw [hu_val j, hu_val i.succ, ite_eq_right hj0, ite_eq_right (Fin.succ_ne_zero i)]
    · simp [hj]
  have htailB : (∑ i : Fin m, ∑ j : Fin (m + 1),
      if i.succ ≤ j ∧ u.signedVal i.succ + u.signedVal j < 0 then 1 else 0) =
      ∑ i : Fin m, ∑ j : Fin (m + 1),
        if i.succ ≤ j ∧ w.signedVal i.succ + w.signedVal j < 0 then 1 else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : i.succ ≤ j
    · have hj0 : j ≠ 0 := fun h ↦ Fin.succ_ne_zero i (le_antisymm (h ▸ hj) (Fin.zero_le _))
      rw [hu_val j, hu_val i.succ, ite_eq_right hj0, ite_eq_right (Fin.succ_ne_zero i)]
    · simp [hj]
  have hu_neg : u.IsNegative 0 ↔ ¬ w.IsNegative 0 := by
    rw [w.isNegative_iff_signedVal_lt_zero, u.isNegative_iff_signedVal_lt_zero,
      hu_val 0, ite_eq_left rfl]
    have := w.signedVal_ne_zero 0; omega
  change u.invCount = _
  rw [invCount_def, invCount_def, hcardA u, hcardB u, hcardA w, hcardB w]
  by_cases hneg : w.IsNegative 0
  · have hnot : ¬ u.IsNegative 0 := fun h ↦ (hu_neg.mp h) hneg
    simp only [hneg, hnot, ↓reduceIte, zero_add]; omega
  · have hpos : u.IsNegative 0 := hu_neg.mpr hneg
    simp only [hneg, hpos, ↓reduceIte, zero_add]; omega

/-- When coordinate `0` of `w : SignedPerm (m + 1)` is negative, right multiplication by
`flipGen 0` decreases `invCount` by `1`. -/
theorem invCount_mul_flipGen_zero_of_isNegative {m : ℕ} {w : SignedPerm (m + 1)}
    (h : w.IsNegative 0) : (w * flipGen 0).invCount + 1 = w.invCount := by
  have hpos : 0 < w.invCount := by
    rw [invCount_def]
    refine Nat.add_pos_right _ (Finset.card_pos.mpr ⟨(0, 0), ?_⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_rfl]
    have := (w.isNegative_iff_signedVal_lt_zero 0).mp h; omega
  rw [invCount_mul_flipGen_zero, ite_eq_left h]; omega

/-- When coordinate `0` of `w : SignedPerm (m + 1)` is positive, right multiplication by
`flipGen 0` increases `invCount` by `1`. -/
theorem invCount_mul_flipGen_zero_of_not_isNegative {m : ℕ} {w : SignedPerm (m + 1)}
    (h : ¬ w.IsNegative 0) : (w * flipGen 0).invCount = w.invCount + 1 := by
  rw [invCount_mul_flipGen_zero, ite_eq_right h]

private lemma swapGen_lt_swapGen_iff (i : Fin (n - 1)) {x y : Fin n}
    (hne : ¬ (x = ⟨i.val, by omega⟩ ∧ y = ⟨i.val + 1, by omega⟩))
    (hne' : ¬ (x = ⟨i.val + 1, by omega⟩ ∧ y = ⟨i.val, by omega⟩)) :
    (swapGen i).perm x < (swapGen i).perm y ↔ x < y := by
  simp only [Fin.lt_def, val_swapGen_perm]; simp only [Fin.ext_iff, not_and] at hne hne'
  split_ifs <;> omega

private lemma card_sum_lt_zero_mul_swapGen (w : SignedPerm n) (i : Fin (n - 1)) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 ≤ p.2 ∧ (w * swapGen i).signedVal p.1 + (w * swapGen i).signedVal p.2 < 0).card =
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 ≤ p.2 ∧ w.signedVal p.1 + w.signedVal p.2 < 0).card := by
  let a : Fin n := ⟨i.val, by omega⟩
  let b : Fin n := ⟨i.val + 1, by omega⟩
  let τ := (swapGen i).perm
  have hττ : ∀ z, τ (τ z) = z := fun z ↦ by simp [τ, swapGen_perm]
  have hτa : τ a = b := by simp [τ, a, b, swapGen_perm]
  have hτb : τ b = a := by simp [τ, a, b, swapGen_perm]
  have hτab : ∀ z, τ z = a ↔ z = b :=
    fun z ↦ ⟨fun h ↦ τ.injective (h.trans hτb.symm), fun h ↦ h ▸ hτb⟩
  have hτba : ∀ z, τ z = b ↔ z = a :=
    fun z ↦ ⟨fun h ↦ τ.injective (h.trans hτa.symm), fun h ↦ h ▸ hτa⟩
  let f : Fin n × Fin n → Fin n × Fin n :=
    fun p ↦ if p = (a, b) ∨ p = (b, a) then p else (τ p.1, τ p.2)
  have hf_val : ∀ p, (w * swapGen i).signedVal p.1 + (w * swapGen i).signedVal p.2 =
      w.signedVal (f p).1 + w.signedVal (f p).2 := fun p ↦ by
    simp only [f, signedVal_mul_swapGen]
    change (w.signedVal (τ p.1) + w.signedVal (τ p.2)) = _
    split_ifs with h
    · rcases h with rfl | rfl <;> simp [hτa, hτb, add_comm]
    · rfl
  have hf_le : ∀ p, p.1 ≤ p.2 ↔ (f p).1 ≤ (f p).2 := fun ⟨x, y⟩ ↦ by
    simp only [f]
    split_ifs with h
    · rfl
    · push Not at h
      have h1' : ¬ (x = a ∧ y = b) := fun ⟨hx, hy⟩ ↦ h.1 (Prod.ext hx hy)
      have h2' : ¬ (x = b ∧ y = a) := fun ⟨hx, hy⟩ ↦ h.2 (Prod.ext hx hy)
      rcases eq_or_ne x y with rfl | hxy
      · simp
      · have hτne : τ x ≠ τ y := fun he ↦ hxy (τ.injective he)
        rw [le_iff_lt_or_eq, le_iff_lt_or_eq]
        simp only [hxy, or_false, hτne]
        exact (swapGen_lt_swapGen_iff i h1' h2').symm
  have hf_invol : ∀ p, f (f p) = p := fun p ↦ by
    by_cases h1 : p = (a, b) ∨ p = (b, a)
    · simp only [f, ite_eq_left h1]
    · have h2 : ¬ ((τ p.1, τ p.2) = (a, b) ∨ (τ p.1, τ p.2) = (b, a)) := by
        simp only [Prod.mk.injEq, hτab, hτba]
        rintro (⟨hp1, hp2⟩ | ⟨hp1, hp2⟩)
        · exact h1 (Or.inr (Prod.ext hp1 hp2))
        · exact h1 (Or.inl (Prod.ext hp1 hp2))
      simp only [f, ite_eq_right h1, ite_eq_right h2, hττ]
  refine Finset.card_bij (fun p _ ↦ f p) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨(hf_le p).mp hp.1, by rw [← hf_val p]; exact hp.2⟩
  · intro p _ q _ he; have := congrArg f he; rwa [hf_invol, hf_invol] at this
  · intro q hq
    refine ⟨f q, ?_, hf_invol q⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact ⟨(hf_le (f q)).mpr (by rw [hf_invol]; exact hq.1), by rw [hf_val, hf_invol]; exact hq.2⟩

private lemma invCount_mul_swapGen_aux {w : SignedPerm n} {i : Fin (n - 1)}
    (h : w.signedVal ⟨i.val, by omega⟩ < w.signedVal ⟨i.val + 1, by omega⟩) :
    (w * swapGen i).invCount = w.invCount + 1 := by
  let a : Fin n := ⟨i.val, by omega⟩
  let b : Fin n := ⟨i.val + 1, by omega⟩
  let τ := (swapGen i).perm
  let e : Fin n × Fin n ≃ Fin n × Fin n := Equiv.prodCongr τ τ
  have hτ : τ.symm = τ := by ext k; simp [τ, swapGen_perm]
  have hτa : τ a = b := by simp [τ, a, b, swapGen_perm]
  have hτb : τ b = a := by simp [τ, a, b, swapGen_perm]
  have hset : (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ (w * swapGen i).signedVal p.2 < (w * swapGen i).signedVal p.1) =
      insert (a, b) ((Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ w.signedVal p.2 < w.signedVal p.1).map e.toEmbedding) := by
    ext ⟨x, y⟩
    rw [Finset.mem_insert, Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Prod.mk.injEq, e, Equiv.prodCongr_symm,
      Equiv.prodCongr_apply, Prod.map_apply, hτ, signedVal_mul_swapGen]
    constructor
    · rintro ⟨hxy, hv⟩
      by_cases h1 : x = a ∧ y = b
      · exact Or.inl h1
      · have h2 : ¬ (x = b ∧ y = a) := fun ⟨hx, hy⟩ ↦ by
          have : a < b := Fin.lt_def.mpr (by simp [a, b])
          rw [hx, hy] at hxy; exact lt_asymm hxy this
        exact Or.inr ⟨(swapGen_lt_swapGen_iff i h1 h2).mpr hxy, hv⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hτxy, hv⟩)
      · refine ⟨Fin.lt_def.mpr (by simp [a, b]), ?_⟩
        change w.signedVal (τ b) < w.signedVal (τ a); rw [hτa, hτb]; exact h
      · refine ⟨?_, hv⟩
        by_contra hnot
        rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hyx
        · exact lt_irrefl _ hτxy
        · by_cases h1 : y = a ∧ x = b
          · rw [h1.1, h1.2] at hv; change w.signedVal (τ a) < w.signedVal (τ b) at hv
            rw [hτa, hτb] at hv; exact lt_asymm hv h
          · have h2 : ¬ (y = b ∧ x = a) := fun ⟨hy, hx⟩ ↦ by
              have : a < b := Fin.lt_def.mpr (by simp [a, b])
              rw [hy, hx] at hyx; exact lt_asymm hyx this
            exact lt_asymm ((swapGen_lt_swapGen_iff i h1 h2).mpr hyx) hτxy
  have hnotMem : (a, b) ∉ (Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 < p.2 ∧ w.signedVal p.2 < w.signedVal p.1).map e.toEmbedding := by
    rw [Finset.mem_map_equiv, Finset.mem_filter]
    simp only [e, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, hτ, hτa, hτb]
    rintro ⟨-, hba, -⟩; exact lt_asymm hba (Fin.lt_def.mpr (by simp [a, b]))
  rw [invCount_def, invCount_def, card_sum_lt_zero_mul_swapGen, hset,
    Finset.card_insert_of_notMem hnotMem, Finset.card_map]; omega

/-- Right-multiplying `w : SignedPerm n` by `swapGen i` decreases `invCount` by `1` when
`w.signedVal (i + 1) < w.signedVal i`, and increases it by `1` otherwise. -/
theorem invCount_mul_swapGen (w : SignedPerm n) (i : Fin (n - 1)) :
    (w * swapGen i).invCount =
      if w.signedVal ⟨i.val + 1, by omega⟩ < w.signedVal ⟨i.val, by omega⟩
      then w.invCount - 1 else w.invCount + 1 := by
  let a : Fin n := ⟨i.val, by omega⟩
  let b : Fin n := ⟨i.val + 1, by omega⟩
  have hne : w.signedVal a ≠ w.signedVal b := fun h ↦ by
    have hnat := congrArg Int.natAbs h; simp only [natAbs_signedVal] at hnat
    have : a.val = b.val := congrArg Fin.val (w.perm.injective (Fin.ext (Nat.succ.inj hnat)))
    simp [a, b] at this
  split_ifs with hlt
  · have hlt' : (w * swapGen i).signedVal a < (w * swapGen i).signedVal b := by
      rw [signedVal_mul_swapGen, signedVal_mul_swapGen]
      have ha : (swapGen i).perm a = b := by ext; simp [a, b]
      have hb : (swapGen i).perm b = a := by ext; simp [a, b]
      rw [ha, hb]; exact hlt
    have hadd := invCount_mul_swapGen_aux hlt'
    rw [mul_swapGen_mul_self] at hadd; omega
  · exact invCount_mul_swapGen_aux (lt_of_le_of_ne (not_lt.mp hlt) hne)

/-- When `w.signedVal i < w.signedVal (i + 1)`, right multiplication by `swapGen i` increases
`invCount` by `1`. -/
theorem invCount_mul_swapGen_of_lt {w : SignedPerm n} {i : Fin (n - 1)}
    (h : w.signedVal ⟨i.val, by omega⟩ < w.signedVal ⟨i.val + 1, by omega⟩) :
    (w * swapGen i).invCount = w.invCount + 1 := invCount_mul_swapGen_aux h

/-- When `w.signedVal (i + 1) < w.signedVal i`, right multiplication by `swapGen i` decreases
`invCount` by `1`. -/
theorem invCount_mul_swapGen_of_gt {w : SignedPerm n} {i : Fin (n - 1)}
    (h : w.signedVal ⟨i.val + 1, by omega⟩ < w.signedVal ⟨i.val, by omega⟩) :
    (w * swapGen i).invCount + 1 = w.invCount := by
  have hpos : 0 < w.invCount := by
    rw [invCount_def]
    refine Nat.add_pos_left (Finset.card_pos.mpr ⟨(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩), ?_⟩) _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; exact ⟨by omega, h⟩
  rw [invCount_mul_swapGen, ite_eq_left h]; omega

/-- The longest element `-I ∈ SignedPerm n`, fixing all positions and negating all signs. -/
@[expose] def longestElement (n : ℕ) : SignedPerm n := ⟨1, fun _ ↦ true⟩

lemma longestElement_def (n : ℕ) : longestElement n = ⟨1, fun _ ↦ true⟩ := rfl

@[simp, grind =] lemma longestElement_perm (n : ℕ) : (longestElement n).perm = 1 := rfl

@[simp, grind =] lemma longestElement_sign (n : ℕ) (k : Fin n) :
    (longestElement n).sign k = true := rfl

@[simp, grind =] lemma signedVal_longestElement (n : ℕ) (k : Fin n) :
    (longestElement n).signedVal k = -((k.val : ℤ) + 1) := by simp [signedVal_def]

@[simp, grind =] lemma signedVal_longestElement_mul (w : SignedPerm n) (k : Fin n) :
    (longestElement n * w).signedVal k = -w.signedVal k := by
  rw [signedVal_mul, signedVal_longestElement, w.signedVal_def]
  by_cases hs : w.sign k = true <;> simp [hs]

/-- The longest element `longestElement n` is an involution. -/
@[simp, grind =] theorem longestElement_mul_self (n : ℕ) :
    longestElement n * longestElement n = 1 :=
  SignedPerm.ext (by simp) (funext fun k ↦ by simp)

@[simp, grind =] lemma longestElement_inv (n : ℕ) :
    (longestElement n)⁻¹ = longestElement n :=
  inv_eq_iff_mul_eq_one.mpr (longestElement_mul_self n)

/-- The longest element `longestElement n` is central in `SignedPerm n`. -/
theorem longestElement_mul_comm (w : SignedPerm n) :
    longestElement n * w = w * longestElement n :=
  SignedPerm.ext (by simp) (funext fun k ↦ by simp [Bool.xor_comm])

private theorem invCount_longestElement_mul_add (w : SignedPerm n) :
    (longestElement n * w).invCount + w.invCount = n ^ 2 := by
  have h1 : (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ (longestElement n * w).signedVal p.2 <
          (longestElement n * w).signedVal p.1).card +
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ w.signedVal p.2 < w.signedVal p.1).card =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card := by
    have hcomp : (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ (longestElement n * w).signedVal p.2 <
          (longestElement n * w).signedVal p.1) =
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).filter
          (fun p ↦ ¬ w.signedVal p.2 < w.signedVal p.1) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, signedVal_longestElement_mul]
      refine ⟨fun ⟨hij, _⟩ ↦ ⟨hij, by omega⟩, fun ⟨hij, hnot⟩ ↦ ⟨hij, ?_⟩⟩
      have hne : w.signedVal i ≠ w.signedVal j := fun he ↦ by
        have hnat := congrArg Int.natAbs he; simp only [natAbs_signedVal] at hnat
        exact hij.ne (w.perm.injective (Fin.ext (Nat.succ.inj hnat)))
      omega
    rw [hcomp, add_comm]
    have hsp := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2)
      (fun p ↦ w.signedVal p.2 < w.signedVal p.1)
    rwa [Finset.filter_filter] at hsp
  have h2 : (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 ≤ p.2 ∧ (longestElement n * w).signedVal p.1 +
          (longestElement n * w).signedVal p.2 < 0).card +
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 ≤ p.2 ∧ w.signedVal p.1 + w.signedVal p.2 < 0).card =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≤ p.2).card := by
    have hcomp : (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 ≤ p.2 ∧ (longestElement n * w).signedVal p.1 +
          (longestElement n * w).signedVal p.2 < 0) =
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≤ p.2).filter
          (fun p ↦ ¬ w.signedVal p.1 + w.signedVal p.2 < 0) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, signedVal_longestElement_mul]
      refine ⟨fun ⟨hij, _⟩ ↦ ⟨hij, by omega⟩, fun ⟨hij, hnot⟩ ↦ ⟨hij, ?_⟩⟩
      have hsum_ne : w.signedVal i + w.signedVal j ≠ 0 := by
        rcases eq_or_ne i j with rfl | hne
        · have := w.signedVal_ne_zero i; omega
        · intro hsum
          have hnat : (w.signedVal i).natAbs = (w.signedVal j).natAbs := by omega
          simp only [natAbs_signedVal] at hnat
          exact hne (w.perm.injective (Fin.ext (Nat.succ.inj hnat)))
      omega
    rw [hcomp, add_comm]
    have hsp := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≤ p.2)
      (fun p ↦ w.signedVal p.1 + w.signedVal p.2 < 0)
    rwa [Finset.filter_filter] at hsp
  have hlt_eq : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ ¬ p.1 ≤ p.2).card :=
    Finset.card_equiv (Equiv.prodComm (Fin n) (Fin n)) fun ⟨i, j⟩ ↦ by simp [not_le]
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n × Fin n))) (fun p ↦ p.1 ≤ p.2)
  rw [← hlt_eq, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
  rw [invCount_def, invCount_def]
  have : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card +
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≤ p.2).card = n ^ 2 := by rw [sq]; omega
  omega

/-- Every signed permutation in `SignedPerm n` has inversion count at most `n ^ 2`. -/
theorem invCount_le_sq (w : SignedPerm n) : w.invCount ≤ n ^ 2 := by
  have h := invCount_longestElement_mul_add w; omega

/-- Multiplying on the left by `longestElement n` complements the inversion count in `n ^ 2`. -/
theorem invCount_longestElement_mul (w : SignedPerm n) :
    (longestElement n * w).invCount = n ^ 2 - w.invCount := by
  have h := invCount_longestElement_mul_add w; omega

/-- The longest element `longestElement n` has inversion count `n ^ 2`. -/
theorem invCount_longestElement (n : ℕ) : (longestElement n).invCount = n ^ 2 := by
  simpa using invCount_longestElement_mul (1 : SignedPerm n)

/-- Any element of `SignedPerm n` attaining inversion count `n ^ 2` equals `longestElement n`. -/
theorem eq_longestElement_of_invCount_eq_sq {w : SignedPerm n} (h : w.invCount = n ^ 2) :
    w = longestElement n := by
  have h0 : (longestElement n * w).invCount = 0 := by
    rw [invCount_longestElement_mul, h, Nat.sub_self]
  have h1 := (invCount_eq_zero_iff (longestElement n * w)).mp h0
  calc w = longestElement n * (longestElement n * w) := by
        rw [← mul_assoc, longestElement_mul_self, one_mul]
    _ = longestElement n := by rw [h1, mul_one]

end InversionCount

section CoxeterSystem

private lemma signedVal_flipGen_zero_mul {m : ℕ} (τ : SignedPerm (m + 1)) (k : Fin (m + 1)) :
    (flipGen 0 * τ).signedVal k =
      if τ.signedVal k = 1 then -1
      else if τ.signedVal k = -1 then 1 else τ.signedVal k := by
  rw [signedVal_mul, signedVal_flipGen, signedVal_def]
  by_cases hp0 : τ.perm k = 0 <;> by_cases hs : τ.sign k = true <;> simp [hp0, hs] <;> omega

private lemma exists_prod_eraseIdx_eq_mul_flipGen_zero {m : ℕ} (ω : List (Fin (m + 1)))
    (h : (ω.map coxeterSimpleRev).prod.IsNegative 0) :
    ∃ j < ω.length, ((ω.eraseIdx j).map coxeterSimpleRev).prod =
      (ω.map coxeterSimpleRev).prod * flipGen 0 := by
  induction ω with
  | nil =>
    simp only [List.map_nil, List.prod_nil] at h; exact absurd h (not_isNegative_one (m + 1) 0)
  | cons a ω ih =>
    simp only [List.map_cons, List.prod_cons] at h ⊢
    set τ := (ω.map coxeterSimpleRev).prod
    by_cases hτ : τ.IsNegative 0
    · obtain ⟨j, hj, he⟩ := ih hτ
      exact ⟨j + 1, by simpa using hj, by simp [he, mul_assoc]⟩
    · have hτsign : τ.sign 0 = false := Bool.eq_false_iff.mpr hτ
      have ha_sign : (coxeterSimpleRev a).sign (τ.perm 0) = true := by
        simpa only [isNegative_iff, mul_sign, hτsign, Bool.xor_false] using h
      cases a using Fin.cases with
      | succ k => simp at ha_sign
      | zero =>
        simp only [coxeterSimpleRev_zero, flipGen_sign, decide_eq_true_eq] at ha_sign
        have hcomm : τ * flipGen 0 = flipGen 0 * τ := by
          refine eq_of_forall_signedVal fun k ↦ ?_
          rw [signedVal_mul_flipGen, signedVal_flipGen_zero_mul]
          by_cases hk0 : k = 0
          · subst hk0; simp [signedVal_def, ha_sign, hτsign]
          · have hpk0 : τ.perm k ≠ 0 := fun he ↦ hk0 (τ.perm.injective (he.trans ha_sign.symm))
            have hnat : (τ.signedVal k).natAbs ≠ 1 := by
              rw [natAbs_signedVal]; have : (τ.perm k).val ≠ 0 := fun hv ↦ hpk0 (Fin.ext hv); omega
            have h1 : τ.signedVal k ≠ 1 := fun he ↦ hnat (by simp [he])
            have hm1 : τ.signedVal k ≠ -1 := fun he ↦ hnat (by simp [he])
            simp [hk0, h1, hm1]
        refine ⟨0, by simp, ?_⟩
        rw [List.eraseIdx_cons_zero, coxeterSimpleRev_zero, mul_assoc, hcomm, ← mul_assoc,
          flipGen_mul_self, one_mul]

private lemma eq_of_swapGen_lt {m : ℕ} (k : Fin m) {p q : Fin (m + 1)} (hpq : p < q)
    (h : ((swapGen (n := m + 1) k).perm q : ℕ) < ((swapGen (n := m + 1) k).perm p : ℕ)) :
    p = k.castSucc ∧ q = k.succ := by
  rw [Fin.lt_def] at hpq
  simp only [val_swapGen_perm, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h ⊢
  split_ifs at h <;> omega

private lemma exists_prod_eraseIdx_eq_mul_swapGen {m : ℕ} (ω : List (Fin (m + 1))) (i : Fin m)
    (h : (ω.map coxeterSimpleRev).prod.signedVal i.succ <
      (ω.map coxeterSimpleRev).prod.signedVal i.castSucc) :
    ∃ j < ω.length, ((ω.eraseIdx j).map coxeterSimpleRev).prod =
      (ω.map coxeterSimpleRev).prod * swapGen (n := m + 1) i := by
  induction ω with
  | nil =>
    simp only [List.map_nil, List.prod_nil, signedVal_one, Fin.val_succ, Fin.val_castSucc] at h
    omega
  | cons a ω ih =>
    simp only [List.map_cons, List.prod_cons] at h ⊢
    set τ := (ω.map coxeterSimpleRev).prod
    have hne : τ.signedVal i.castSucc ≠ τ.signedVal i.succ := fun he ↦ by
      have hnat := congrArg Int.natAbs he; simp only [natAbs_signedVal] at hnat
      have hperm := congrArg Fin.val (τ.perm.injective (Fin.ext (Nat.succ.inj hnat)))
      simp at hperm
    rcases lt_or_gt_of_ne hne with hτ | hτ
    · cases a using Fin.cases with
      | zero =>
        exfalso
        rw [coxeterSimpleRev_zero, signedVal_flipGen_zero_mul, signedVal_flipGen_zero_mul] at h
        have hnat_ne : (τ.signedVal i.castSucc).natAbs ≠ (τ.signedVal i.succ).natAbs := fun hn ↦ by
          simp only [natAbs_signedVal] at hn
          have hp := congrArg Fin.val (τ.perm.injective (Fin.ext (Nat.succ.inj hn))); simp at hp
        have hnz1 := τ.signedVal_ne_zero i.castSucc; have hnz2 := τ.signedVal_ne_zero i.succ
        split_ifs at h <;> omega
      | succ k =>
        simp only [coxeterSimpleRev_succ] at h ⊢
        have hmul : ∀ x : Fin (m + 1), (swapGen (n := m + 1) k * τ).signedVal x =
            (if τ.sign x then (-1 : ℤ) else 1) *
              (((swapGen (n := m + 1) k).perm (τ.perm x)).val + 1) := fun x ↦ by
          rw [signedVal_mul, signedVal_def, swapGen_sign]; simp
        rw [hmul i.succ, hmul i.castSucc] at h
        have hcomm : τ * swapGen (n := m + 1) i = swapGen (n := m + 1) k * τ := by
          have hperm_eq : τ.perm * (swapGen (n := m + 1) i).perm =
                (swapGen (n := m + 1) k).perm * τ.perm ∧
              τ.sign i.castSucc = τ.sign i.succ := by
            by_cases hsi : τ.sign i.castSucc = true <;> by_cases hsj : τ.sign i.succ = true
            · have hpq : τ.perm i.succ < τ.perm i.castSucc := by
                have hd1 := τ.signedVal_def i.castSucc; have hd2 := τ.signedVal_def i.succ
                simp only [hsi, hsj, ↓reduceIte, neg_one_mul] at hd1 hd2
                exact Fin.lt_def.mpr (by omega)
              have hswap_lt : ((swapGen (n := m + 1) k).perm (τ.perm i.castSucc) : ℕ) <
                  ((swapGen (n := m + 1) k).perm (τ.perm i.succ) : ℕ) := by
                simp only [hsi, hsj, ↓reduceIte, neg_one_mul] at h; omega
              obtain ⟨hq, hp⟩ := eq_of_swapGen_lt k hpq hswap_lt
              refine ⟨?_, by rw [hsi, hsj]⟩
              rw [swapGen_perm_castSucc, swapGen_perm_castSucc,
                Equiv.mul_swap_eq_swap_mul, hp, hq, Equiv.swap_comm]
            · have hsj' : τ.sign i.succ = false := Bool.eq_false_iff.mpr hsj
              simp only [hsi, hsj', ↓reduceIte, neg_one_mul, Bool.false_eq_true, one_mul] at h
              omega
            · have hsi' : τ.sign i.castSucc = false := Bool.eq_false_iff.mpr hsi
              have hd1 := τ.signedVal_def i.castSucc; have hd2 := τ.signedVal_def i.succ
              rw [hsi'] at hd1; rw [hsj] at hd2
              simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] at hd1 hd2
              omega
            · have hsi' : τ.sign i.castSucc = false := Bool.eq_false_iff.mpr hsi
              have hsj' : τ.sign i.succ = false := Bool.eq_false_iff.mpr hsj
              have hpq : τ.perm i.castSucc < τ.perm i.succ := by
                have hd1 := τ.signedVal_def i.castSucc; have hd2 := τ.signedVal_def i.succ
                simp only [hsi', hsj', Bool.false_eq_true, ↓reduceIte, one_mul] at hd1 hd2
                exact Fin.lt_def.mpr (by omega)
              have hswap_lt : ((swapGen (n := m + 1) k).perm (τ.perm i.succ) : ℕ) <
                  ((swapGen (n := m + 1) k).perm (τ.perm i.castSucc) : ℕ) := by
                simp only [hsi', hsj', Bool.false_eq_true, ↓reduceIte, one_mul] at h; omega
              obtain ⟨hp, hq⟩ := eq_of_swapGen_lt k hpq hswap_lt
              refine ⟨?_, by rw [hsi', hsj']⟩
              rw [swapGen_perm_castSucc, swapGen_perm_castSucc,
                Equiv.mul_swap_eq_swap_mul, hp, hq]
          refine SignedPerm.ext (by simpa only [mul_perm] using hperm_eq.1) (funext fun x ↦ ?_)
          simp only [mul_sign, swapGen_sign, Bool.xor_false, Bool.false_xor]
          rw [swapGen_perm_castSucc, Equiv.swap_apply_def]
          split_ifs with h1 h2
          · rw [h1, hperm_eq.2]
          · rw [h2, ← hperm_eq.2]
          · rfl
        refine ⟨0, by simp, ?_⟩
        rw [List.eraseIdx_cons_zero, mul_assoc, hcomm, ← mul_assoc, swapGen_mul_self, one_mul]
    · obtain ⟨j, hj, he⟩ := ih hτ
      exact ⟨j + 1, by simpa using hj, by simp [he, mul_assoc]⟩

private noncomputable def toSignedPerm (n : ℕ) : (CoxeterMatrix.B n).Group →* SignedPerm n :=
  (CoxeterMatrix.B n).toCoxeterSystem.lift
    ⟨coxeterSimple, fun i j ↦ by
      rw [← orderOf_coxeterSimple_mul_coxeterSimple]; exact pow_orderOf_eq_one _⟩

private lemma toSignedPerm_simple {n : ℕ} (i : Fin n) :
    toSignedPerm n ((CoxeterMatrix.B n).toCoxeterSystem.simple i) = coxeterSimple i :=
  CoxeterSystem.lift_apply_simple _ _ i

private lemma toSignedPerm_wordProd {n : ℕ} (ω : List (Fin n)) :
    toSignedPerm n ((CoxeterMatrix.B n).toCoxeterSystem.wordProd ω) =
      (ω.map coxeterSimple).prod := by
  rw [CoxeterSystem.wordProd, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ ↦ toSignedPerm_simple i)

private lemma exists_descent_of_invCount_ne_zero {m : ℕ} {w : SignedPerm (m + 1)}
    (hw : w.invCount ≠ 0) :
    w.IsNegative 0 ∨ ∃ i : Fin m, w.signedVal i.succ < w.signedVal i.castSucc := by
  by_contra h
  push Not at h
  rcases h with ⟨h0, hle_step⟩
  have hpos0 : 0 < w.signedVal 0 := by
    have := (w.isNegative_iff_signedVal_lt_zero 0).not.mp h0
    have := w.signedVal_ne_zero 0; omega
  have hmono : ∀ a b : Fin (m + 1), a ≤ b → w.signedVal a ≤ w.signedVal b := by
    intro a b hab
    induction hb : b.val using Nat.strong_induction_on generalizing b with
    | _ k ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · rcases k with _ | k
        · have : a.val < b.val := hlt; omega
        · let b' : Fin (m + 1) := ⟨k, by omega⟩
          have hab' : a ≤ b' := Fin.le_def.mpr (by have : a.val < b.val := hlt; simp [b']; omega)
          have h1 := ih k (Nat.lt_succ_self k) b' hab' rfl
          have hcast : (⟨k, by omega⟩ : Fin m).castSucc = b' := rfl
          have hsucc : (⟨k, by omega⟩ : Fin m).succ = b := Fin.ext (by simp [hb])
          have hstep' := hle_step ⟨k, by omega⟩
          rw [hcast, hsucc] at hstep'
          exact h1.trans hstep'
  have h1 : (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) ↦
      p.1 < p.2 ∧ w.signedVal p.2 < w.signedVal p.1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; rintro p - ⟨hp, hv⟩
    exact absurd (hmono p.1 p.2 hp.le) (not_le.mpr hv)
  have h2 : (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) ↦
      p.1 ≤ p.2 ∧ w.signedVal p.1 + w.signedVal p.2 < 0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; rintro p - ⟨_, hv⟩
    have ha := hpos0.trans_le (hmono 0 p.1 (Fin.zero_le _))
    have hb := hpos0.trans_le (hmono 0 p.2 (Fin.zero_le _))
    omega
  apply hw; rw [invCount_def, h1, h2]; simp

private lemma exists_word_rev_of_invCount {n : ℕ} (k : ℕ) :
    ∀ w : SignedPerm n, w.invCount = k →
      ∃ ω : List (Fin n), (ω.map coxeterSimpleRev).prod = w ∧ ω.length = k := by
  induction k with
  | zero =>
    intro w hw; obtain rfl : w = 1 := (invCount_eq_zero_iff w).mp hw; exact ⟨[], by simp, rfl⟩
  | succ k ih =>
    intro w hw
    cases n with
    | zero =>
      have hw1 : w = 1 := SignedPerm.ext (Equiv.Perm.ext fun i ↦ i.elim0) (funext fun i ↦ i.elim0)
      rw [hw1, invCount_one] at hw; omega
    | succ m =>
      rcases exists_descent_of_invCount_ne_zero (by omega : w.invCount ≠ 0) with h0 | ⟨i, hi⟩
      · have hw' : (w * flipGen 0).invCount = k := by
          have := invCount_mul_flipGen_zero_of_isNegative h0; omega
        obtain ⟨ω, hω, hlen⟩ := ih (w * flipGen 0) hw'
        refine ⟨ω ++ [0], ?_, by simp [hlen]⟩
        simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, hω,
          coxeterSimpleRev_zero, mul_flipGen_mul_self]
      · have hw' : (w * swapGen (n := m + 1) i).invCount = k := by
          have := invCount_mul_swapGen_of_gt (w := w) (i := i) hi; omega
        obtain ⟨ω, hω, hlen⟩ := ih (w * swapGen (n := m + 1) i) hw'
        refine ⟨ω ++ [i.succ], ?_, by simp [hlen]⟩
        simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, hω,
          coxeterSimpleRev_succ, mul_swapGen_mul_self]

private lemma invCount_prod_coxeterSimpleRev_le {n : ℕ} (ω : List (Fin n)) :
    (ω.map coxeterSimpleRev).prod.invCount ≤ ω.length := by
  induction ω using List.reverseRecOn with
  | nil => simp
  | append_singleton ω a ih =>
    simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      List.length_append, List.length_singleton]
    cases n with
    | zero => exact a.elim0
    | succ m =>
      cases a using Fin.cases with
      | zero => rw [coxeterSimpleRev_zero, invCount_mul_flipGen_zero]; split_ifs <;> omega
      | succ k => rw [coxeterSimpleRev_succ, invCount_mul_swapGen]; split_ifs <;> omega

private lemma isLeast_invCount {n : ℕ} (w : SignedPerm n) :
    IsLeast {k | ∃ ω : List (Fin n),
      toSignedPerm n ((CoxeterMatrix.B n).toCoxeterSystem.wordProd ω) = w ∧ ω.length = k}
      w.invCount := by
  constructor
  · obtain ⟨ω, hω, hlen⟩ := exists_word_rev_of_invCount w.invCount w rfl
    refine ⟨ω.map Fin.rev, ?_, by simp [hlen]⟩
    rw [toSignedPerm_wordProd, List.map_map]
    have hcomp : (coxeterSimple (n := n)) ∘ Fin.rev = coxeterSimpleRev :=
      funext fun i ↦ coxeterSimple_rev i
    rwa [hcomp]
  · rintro k ⟨ω, rfl, rfl⟩
    rw [toSignedPerm_wordProd]
    have hmap : (ω.map coxeterSimple).prod = ((ω.map Fin.rev).map coxeterSimpleRev).prod := by
      rw [List.map_map]
      have hcomp : (coxeterSimpleRev (n := n)) ∘ Fin.rev = coxeterSimple := funext fun _ ↦ rfl
      rw [hcomp]
    rw [hmap]
    exact (invCount_prod_coxeterSimpleRev_le (ω.map Fin.rev)).trans_eq (by simp)

private lemma exchange_toSignedPerm {n : ℕ} (ω : List (Fin n)) (i : Fin n)
    (hω : (toSignedPerm n ((CoxeterMatrix.B n).toCoxeterSystem.wordProd ω)).invCount = ω.length)
    (hi : (toSignedPerm n ((CoxeterMatrix.B n).toCoxeterSystem.wordProd ω *
      (CoxeterMatrix.B n).toCoxeterSystem.simple i)).invCount ≤ ω.length) :
    ∃ j < ω.length,
      toSignedPerm n ((CoxeterMatrix.B n).toCoxeterSystem.wordProd (ω.eraseIdx j)) =
        toSignedPerm n ((CoxeterMatrix.B n).toCoxeterSystem.wordProd ω *
          (CoxeterMatrix.B n).toCoxeterSystem.simple i) := by
  simp only [map_mul, toSignedPerm_simple, toSignedPerm_wordProd] at hω hi ⊢
  cases n with
  | zero => exact i.elim0
  | succ m =>
    let ω' := ω.map Fin.rev
    have hmap_eq : (ω.map coxeterSimple).prod = (ω'.map coxeterSimpleRev).prod := by
      simp only [ω', List.map_map]; rfl
    have hlen' : ω'.length = ω.length := by simp [ω']
    rw [hmap_eq] at hω hi ⊢
    rw [coxeterSimple_def] at hi ⊢
    set w := (ω'.map coxeterSimpleRev).prod
    cases hrev : i.rev with
    | mk rv rlt =>
      rcases rv with _ | k'
      · change ∃ j < ω.length, _ = w * coxeterSimpleRev 0
        rw [hrev, show (⟨0, rlt⟩ : Fin (m + 1)) = 0 from rfl] at hi
        rw [coxeterSimpleRev_zero] at hi ⊢
        have hneg : w.IsNegative 0 := by
          rw [invCount_mul_flipGen_zero] at hi
          by_contra hnot; rw [ite_eq_right hnot, hω] at hi; omega
        obtain ⟨j, hj, he⟩ := exists_prod_eraseIdx_eq_mul_flipGen_zero ω' hneg
        refine ⟨j, hlen' ▸ hj, ?_⟩
        have he_map : ((ω.eraseIdx j).map coxeterSimple).prod =
            ((ω'.eraseIdx j).map coxeterSimpleRev).prod := by
          simp only [ω', List.eraseIdx_map, List.map_map]; rfl
        rw [he_map, he]
      · let k : Fin m := ⟨k', by omega⟩
        change ∃ j < ω.length, _ = w * coxeterSimpleRev k.succ
        rw [hrev, show (⟨k' + 1, rlt⟩ : Fin (m + 1)) = k.succ from rfl] at hi
        rw [coxeterSimpleRev_succ] at hi ⊢
        have hdesc : w.signedVal k.succ < w.signedVal k.castSucc := by
          rw [invCount_mul_swapGen] at hi
          by_contra hnot
          have hnot' : ¬ w.signedVal ⟨k.val + 1, by omega⟩ < w.signedVal ⟨k.val, by omega⟩ := hnot
          rw [ite_eq_right hnot', hω] at hi; omega
        obtain ⟨j, hj, he⟩ := exists_prod_eraseIdx_eq_mul_swapGen ω' k hdesc
        refine ⟨j, hlen' ▸ hj, ?_⟩
        have he_map : ((ω.eraseIdx j).map coxeterSimple).prod =
            ((ω'.eraseIdx j).map coxeterSimpleRev).prod := by
          simp only [ω', List.eraseIdx_map, List.map_map]; rfl
        rw [he_map, he]

/-- The hyperoctahedral group `SignedPerm n` as the Coxeter group of type $B_n$
(`CoxeterMatrix.B n`), with simple reflections `coxeterSimple i`. -/
noncomputable def coxeterSystem (n : ℕ) :
    CoxeterSystem (CoxeterMatrix.B n) (SignedPerm n) :=
  (CoxeterMatrix.B n).toCoxeterSystem.ofExchange (toSignedPerm n) invCount
    (fun i j ↦ by
      rw [toSignedPerm_simple, toSignedPerm_simple]
      exact orderOf_coxeterSimple_mul_coxeterSimple i j)
    isLeast_invCount exchange_toSignedPerm

/-- The simple reflections of `SignedPerm.coxeterSystem n` are `SignedPerm.coxeterSimple`. -/
@[simp] theorem coxeterSystem_simple {n : ℕ} (i : Fin n) :
    (coxeterSystem n).simple i = coxeterSimple i := by
  rw [coxeterSystem, CoxeterSystem.ofExchange_simple, toSignedPerm_simple]

/-- A word in `SignedPerm.coxeterSystem n` evaluates to the product of the corresponding
`coxeterSimple` generators. -/
@[simp] theorem coxeterSystem_wordProd {n : ℕ} (ω : List (Fin n)) :
    (coxeterSystem n).wordProd ω = (ω.map coxeterSimple).prod := by
  rw [CoxeterSystem.wordProd, funext coxeterSystem_simple]

/-- Reversed-index type-$B_n$ Coxeter system on `SignedPerm n`, indexed so that `0 ↦ flipGen 0`
and `k + 1 ↦ swapGen k`. -/
noncomputable def coxeterSystemRev (n : ℕ) :
    CoxeterSystem ((CoxeterMatrix.B n).reindex Fin.revPerm) (SignedPerm n) :=
  (coxeterSystem n).reindex Fin.revPerm

/-- The simple reflections of `SignedPerm.coxeterSystemRev n` are `SignedPerm.coxeterSimpleRev`.
-/
@[simp] theorem coxeterSystemRev_simple {n : ℕ} (i : Fin n) :
    (coxeterSystemRev n).simple i = coxeterSimpleRev i := by
  rw [coxeterSystemRev, CoxeterSystem.reindex_simple, coxeterSystem_simple, Fin.revPerm_symm,
    Fin.revPerm_apply, coxeterSimple_rev]

/-- A word in `SignedPerm.coxeterSystemRev n` evaluates to the product of the corresponding
`coxeterSimpleRev` generators. -/
@[simp] theorem coxeterSystemRev_wordProd {n : ℕ} (ω : List (Fin n)) :
    (coxeterSystemRev n).wordProd ω = (ω.map coxeterSimpleRev).prod := by
  rw [CoxeterSystem.wordProd, funext coxeterSystemRev_simple]

/-- The Coxeter length of `w : SignedPerm n` in `SignedPerm.coxeterSystem n` equals its
intrinsic type-$B$ inversion count `w.invCount`. -/
theorem coxeterSystem_length_eq_invCount {n : ℕ} (w : SignedPerm n) :
    (coxeterSystem n).length w = w.invCount := by
  rw [coxeterSystem, CoxeterSystem.length_ofExchange]

/-- The Coxeter length of `w : SignedPerm n` in `SignedPerm.coxeterSystemRev n` equals its
intrinsic type-$B$ inversion count `w.invCount`. -/
theorem coxeterSystemRev_length_eq_invCount {n : ℕ} (w : SignedPerm n) :
    (coxeterSystemRev n).length w = w.invCount := by
  rw [coxeterSystemRev, CoxeterSystem.length_reindex, coxeterSystem_length_eq_invCount]

/-- Index `0` (the sign-flip reflection `flipGen 0`) is a right descent of `w` in
`coxeterSystemRev (n + 1)` if and only if coordinate `0` of `w` is negative. -/
theorem isRightDescent_coxeterSystemRev_zero_iff {n : ℕ} (w : SignedPerm (n + 1)) :
    (coxeterSystemRev (n + 1)).IsRightDescent w 0 ↔ w.IsNegative 0 := by
  rw [CoxeterSystem.IsRightDescent, coxeterSystemRev_simple, coxeterSimpleRev_zero,
    coxeterSystemRev_length_eq_invCount, coxeterSystemRev_length_eq_invCount,
    invCount_mul_flipGen_zero]
  by_cases hneg : w.IsNegative 0
  · have hpos : 0 < w.invCount := by have := invCount_mul_flipGen_zero_of_isNegative hneg; omega
    rw [ite_eq_left hneg]; constructor <;> intro <;> [exact hneg; omega]
  · rw [ite_eq_right hneg]; constructor <;> intro h <;> [omega; exact absurd h hneg]

/-- Index `i.succ` (the adjacent swap `swapGen i`) is a right descent of `w` in
`coxeterSystemRev (n + 1)` if and only if `w.signedVal i.succ < w.signedVal i.castSucc`. -/
theorem isRightDescent_coxeterSystemRev_succ_iff {n : ℕ} (w : SignedPerm (n + 1)) (i : Fin n) :
    (coxeterSystemRev (n + 1)).IsRightDescent w i.succ ↔
      w.signedVal i.succ < w.signedVal i.castSucc := by
  rw [CoxeterSystem.IsRightDescent, coxeterSystemRev_simple, coxeterSimpleRev_succ,
    coxeterSystemRev_length_eq_invCount, coxeterSystemRev_length_eq_invCount,
    invCount_mul_swapGen]
  have hi_eq : (⟨i.val, by omega⟩ : Fin (n + 1)) = i.castSucc := rfl
  have hi1_eq : (⟨i.val + 1, by omega⟩ : Fin (n + 1)) = i.succ := rfl
  rw [hi_eq, hi1_eq]
  by_cases hlt : w.signedVal i.succ < w.signedVal i.castSucc
  · have hpos : 0 < w.invCount := by
      have := invCount_mul_swapGen_of_gt (w := w) (i := i) hlt; omega
    rw [ite_eq_left hlt]; constructor <;> intro <;> [exact hlt; omega]
  · rw [ite_eq_right hlt]; constructor <;> intro h <;> [omega; exact absurd h hlt]

/-- The Poincaré polynomial of `SignedPerm.coxeterSystemRev n` equals that of
`SignedPerm.coxeterSystem n`. -/
theorem poincarePolynomial_coxeterSystemRev (n : ℕ) :
    TauCeti.poincarePolynomial (coxeterSystemRev n) =
      TauCeti.poincarePolynomial (coxeterSystem n) := by
  rw [coxeterSystemRev, TauCeti.poincarePolynomial_reindex]

/-- The Poincaré polynomial of `SignedPerm.coxeterSystem n` has degree `n ^ 2`. -/
theorem natDegree_poincarePolynomial_coxeterSystem (n : ℕ) :
    (TauCeti.poincarePolynomial (coxeterSystem n)).natDegree = n ^ 2 := by
  have hmax := TauCeti.natDegree_poincarePolynomial (coxeterSystem n)
  refine le_antisymm ?_ (hmax.2 ⟨longestElement n, by
    rw [coxeterSystem_length_eq_invCount, invCount_longestElement]⟩)
  obtain ⟨w, hw⟩ := hmax.1
  rw [← hw, coxeterSystem_length_eq_invCount]
  exact w.invCount_le_sq

/-- The Poincaré polynomial of `SignedPerm.coxeterSystem n` is monic (`leadingCoeff = 1`),
as `longestElement n` is the unique element of maximal length `n ^ 2`. -/
theorem leadingCoeff_poincarePolynomial_coxeterSystem (n : ℕ) :
    (TauCeti.poincarePolynomial (coxeterSystem n)).leadingCoeff = 1 := by
  rw [TauCeti.leadingCoeff_poincarePolynomial, natDegree_poincarePolynomial_coxeterSystem]
  norm_cast
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨?_⟩, ⟨⟨longestElement n, by
    rw [coxeterSystem_length_eq_invCount, invCount_longestElement]⟩⟩⟩
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  rw [coxeterSystem_length_eq_invCount] at hu hv
  exact Subtype.ext ((eq_longestElement_of_invCount_eq_sq hu).trans
    (eq_longestElement_of_invCount_eq_sq hv).symm)

end CoxeterSystem

section Witnesses

/-- Concrete `SignedPerm 2` witness: `flipGen 0` has inversion count `1`. -/
theorem invCount_flipGen_finTwo : (flipGen (0 : Fin 2)).invCount = 1 := by decide

/-- Concrete `SignedPerm 2` witness: `swapGen 0` has inversion count `1`. -/
theorem invCount_swapGen_finTwo : (swapGen (0 : Fin 1) : SignedPerm 2).invCount = 1 := by decide

/-- Concrete `SignedPerm 2` witness: `flipGen 0 * swapGen 0` has inversion count `2`. -/
theorem invCount_flipGen_mul_swapGen_finTwo :
    (flipGen (0 : Fin 2) * swapGen (0 : Fin 1)).invCount = 2 := by decide

-- Concrete `SignedPerm 2` witness: `longestElement 2` has inversion count `4` and equals
-- `(flipGen 0 * swapGen 0) ^ 2`.
example :
    (longestElement 2).invCount = 4 ∧
      longestElement 2 = (flipGen (0 : Fin 2) * swapGen (0 : Fin 1)) ^ 2 := by decide

/-- Non-commutativity witness on `SignedPerm 2`: `flipGen 0` and `swapGen 0` do not commute. -/
theorem flipGen_zero_mul_swapGen_zero_ne_finTwo :
    flipGen (0 : Fin 2) * swapGen (0 : Fin 1) ≠ swapGen (0 : Fin 1) * flipGen (0 : Fin 2) := by
  decide

/-- Concrete `SignedPerm 3` witness: `longestElement 3` has inversion count `9` and equals the
maximum Coxeter length. -/
theorem invCount_longestElement_finThree :
    (longestElement 3).invCount = 9 ∧ (coxeterSystem 3).length (longestElement 3) = 9 := by
  refine ⟨invCount_longestElement 3, ?_⟩
  rw [coxeterSystem_length_eq_invCount, invCount_longestElement]; norm_num

-- Concrete `SignedPerm 3` witness: `w = flipGen 0 * swapGen 0 * swapGen 1` has inversion count
-- `3` and `longestElement 3 * w` has complementary inversion count `6`.
example :
    let w : SignedPerm 3 := flipGen 0 * swapGen 0 * swapGen 1
    w.invCount = 3 ∧ (longestElement 3 * w).invCount = 6 := by decide

-- Concrete `SignedPerm 3` descent witness in `coxeterSystemRev 3`: `flipGen 0 * swapGen 0`
-- has `1` as a right descent and neither `0` nor `2` as a right descent.
example :
    let w : SignedPerm 3 := flipGen 0 * swapGen 0
    (coxeterSystemRev 3).IsRightDescent w 1 ∧
      ¬ (coxeterSystemRev 3).IsRightDescent w 0 ∧
      ¬ (coxeterSystemRev 3).IsRightDescent w 2 := by
  dsimp only
  rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
    show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
    isRightDescent_coxeterSystemRev_succ_iff (n := 2) _ 0,
    isRightDescent_coxeterSystemRev_zero_iff (n := 2) _,
    isRightDescent_coxeterSystemRev_succ_iff (n := 2) _ 1]
  decide

-- Non-commutativity and commutation witness on `SignedPerm 3`: `swapGen 0` and `swapGen 1` do
-- not commute, whereas `flipGen 0` and `swapGen 1` commute.
example :
    swapGen (n := 3) 0 * swapGen 1 ≠ swapGen 1 * swapGen 0 ∧
      flipGen (0 : Fin 3) * swapGen (1 : Fin 2) = swapGen (1 : Fin 2) * flipGen (0 : Fin 3) := by
  decide

/-- Concrete Poincaré degree witness on `SignedPerm 3`: the Poincaré polynomial has degree `9`.
-/
theorem natDegree_poincarePolynomial_finThree :
    (TauCeti.poincarePolynomial (coxeterSystem 3)).natDegree = 9 := by
  simpa using natDegree_poincarePolynomial_coxeterSystem 3

end Witnesses

end SignedPerm
