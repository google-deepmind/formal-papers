module

public import PaperLib.Combinatorics.Words.Necklace
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-Binary Self-Dual Sequences and Polynomial-Difference Lifting

This module develops the algebraic and combinatorial theory of **non-binary self-dual sequences
(SDSs)** over modular alphabets `ZMod m` and prime fields `ZMod p`, represented modulo cyclic
rotation via `Necklace (ZMod m) N`.

A length-`N` word `S : Fin N → ZMod m` is a **self-dual sequence** (`IsSelfDualSequence m S`) if
adding the all-ones vector `1` yields a cyclic rotation of `S`, i.e.,
`Necklace.mk (fun j ↦ S j + 1) = Necklace.mk S`. Concatenating `X, X + 1, …, X + (m - 1)` for any
seed word `X : Fin L → ZMod m` produces the canonical self-dual extension
`sdsExtend m X : Fin (m * L) → ZMod m`.

Over a prime alphabet `ZMod p` (`[Fact p.Prime]`) for `1 ≤ n`:
* Every canonical extension `sdsExtend p X` (`X : Fin (p ^ (n - 1)) → ZMod p`) has minimal cyclic
  period `p * p ^ (n - 1) = p ^ n` (`hasMinimalPeriod_sdsExtend_prime_pow`). More generally, a
  self-dual sequence `S : Fin (p ^ n) → ZMod p` has minimal cyclic period `p ^ n` if and only if
  it is not invariant under `p ^ (n - 1)`-step rotation, in which case `S` is cyclically
  equivalent to a nonzero scalar block extension
  `j ↦ X (j % p ^ (n - 1)) + c * (j / p ^ (n - 1))` with `c ≠ 0`
  (`hasMinimalPeriod_of_isSelfDualSequence_prime_pow`). At `n = 1`, minimal period `p` holds
  unconditionally for every self-dual sequence (`hasMinimalPeriod_of_isSelfDualSequence_prime`),
  whereas at `n = 2` a sharpness witness (`exists_isSelfDualSequence_not_minimalPeriod_three_two`)
  exhibits a length-`9` ternary self-dual sequence of period `3`.
* The number of distinct canonical self-dual necklaces of period `p ^ n` is
  `p ^ (p ^ (n - 1) - n)` (`card_canonicalSDSNecklaces_prime_pow`).
* Given a zero-initial word `Z : Fin L → ZMod p` (`Z 0 = 0`), `p - 2` intermediate words
  `Y : Fin (p - 2) → Fin L → ZMod p`, and a seed word `X : Fin L → ZMod p` of length
  `L = p ^ (n - 1)`, the **polynomial-difference lift** `polyDiffLift p L Z Y X` and its canonical
  extension `sdsPolyDiffLift p L Z Y X` construct self-dual sequences of minimal period
  `p ^ (n + 1)` (`isSelfDualSequence_polyDiffLift`, specialized to `p = 3` in
  `isSelfDualSequence_polyDiffLift_three`). Iterating the `L`-step forward difference operator
  `p - 1` times recovers the periodic repetition of `sdsExtend p X`, establishing necklace
  projection onto `X`, uniqueness of `(Z, Y)` for any fixed representative `X`, and a bijection
  from parameter triples `(Z, Y, [X])` onto all canonical self-dual necklaces of period
  `p ^ (n + 1)`.

All results are proved under standard Lean axioms.

## Main declarations

* `InformationTheory.Coding.IsSelfDualSequence`,
  `InformationTheory.Coding.isSelfDualSequence_def`,
  `InformationTheory.Coding.isSelfDualSequence_iff`,
  `InformationTheory.Coding.IsSelfDualSequence.wordRotate`,
  `InformationTheory.Coding.isSelfDualSequence_wordRotate_iff`:
  self-dual sequences over `ZMod m` and rotational invariance.
* `InformationTheory.Coding.sdsExtend`, `InformationTheory.Coding.sdsExtend_def`,
  `InformationTheory.Coding.sdsExtend_apply`, `InformationTheory.Coding.sdsExtend_apply_of_pos`,
  `InformationTheory.Coding.sdsExtend_injective`,
  `InformationTheory.Coding.isSelfDualSequence_sdsExtend`:
  canonical block extension `[X, X + 1, …, X + (m - 1)]` and unconditional self-duality.
* `InformationTheory.Coding.hasMinimalPeriod_sdsExtend_prime_pow`,
  `InformationTheory.Coding.hasMinimalPeriod_of_isSelfDualSequence_prime`,
  `InformationTheory.Coding.hasMinimalPeriod_of_isSelfDualSequence_prime_pow`,
  `InformationTheory.Coding.exists_isSelfDualSequence_not_minimalPeriod_three_two`:
  minimal prime-power periodicity, block-affine decomposition, and sharpness at `n ≥ 2`.
* `InformationTheory.Coding.card_canonicalSDSNecklaces_prime_pow`:
  enumeration formula `p ^ (p ^ (n - 1) - n)` for canonical self-dual necklaces of period `p ^ n`.
* `InformationTheory.Coding.polyDiffLift`, `InformationTheory.Coding.sdsPolyDiffLift`,
  `InformationTheory.Coding.necklace_sdsExtend_eq_of_sdsPolyDiffLift`,
  `InformationTheory.Coding.sdsPolyDiffLift_inj_of_eq_rep`,
  `InformationTheory.Coding.bijective_sdsPolyDiffLift_of_section`,
  `InformationTheory.Coding.isSelfDualSequence_polyDiffLift`,
  `InformationTheory.Coding.isSelfDualSequence_polyDiffLift_three`,
  `InformationTheory.Coding.exists_sdsPolyDiffLift_eq_necklace_ne_Y_three_one`:
  binomial polynomial-difference lifting, finite-difference recovery, section bijection, and
  `p = 3` specialization.
* `InformationTheory.Coding.card_canonicalSDSNecklaces_three_one`,
  `InformationTheory.Coding.necklace_sdsExtend_three_one_eq`,
  `InformationTheory.Coding.card_canonicalSDSNecklaces_three_two`:
  concrete ternary enumeration benchmarks at `(p, n) = (3, 1)` and `(p, n) = (3, 2)`.

## References

* Tuvi Etzion, *Optimal Non-Binary Single-Track Gray Code*, arXiv:2607.13588 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Finset

namespace InformationTheory.Coding

section InternalShift

private def wordShiftLeft {α : Type*} (n k : ℕ) (v : Fin n → α) : Fin n → α :=
  fun i ↦ v (((TauCeti.cyclicShiftPerm n) ^ k) i)

private lemma wordRotate_wordShiftLeft {α : Type*} (n k : ℕ) (v : Fin n → α) :
    wordRotate n k (wordShiftLeft n k v) = v := by ext i; simp [wordRotate_apply, wordShiftLeft]

private lemma wordShiftLeft_wordRotate {α : Type*} (n k : ℕ) (v : Fin n → α) :
    wordShiftLeft n k (wordRotate n k v) = v := by ext i; simp [wordRotate_apply, wordShiftLeft]

private lemma wordShiftLeft_zero {α : Type*} (n : ℕ) (v : Fin n → α) :
    wordShiftLeft n 0 v = v := rfl

private lemma wordShiftLeft_add {α : Type*} (n k₁ k₂ : ℕ) (v : Fin n → α) :
    wordShiftLeft n (k₁ + k₂) v = wordShiftLeft n k₁ (wordShiftLeft n k₂ v) := by
  ext i; rw [Nat.add_comm]; simp only [wordShiftLeft, pow_add, Equiv.Perm.mul_apply]

private lemma wordShiftLeft_self {α : Type*} (n : ℕ) (v : Fin n → α) :
    wordShiftLeft n n v = v := by ext i; simp [wordShiftLeft, TauCeti.cyclicShiftPerm_pow_self]

private lemma wordShiftLeft_mul_self {α : Type*} (n q : ℕ) (v : Fin n → α) :
    wordShiftLeft n (n * q) v = v := by
  induction q with
  | zero => simp [wordShiftLeft_zero]
  | succ q ih => rw [Nat.mul_succ, wordShiftLeft_add, wordShiftLeft_self, ih]

private lemma wordShiftLeft_mod {α : Type*} (n k : ℕ) (v : Fin n → α) :
    wordShiftLeft n (k % n) v = wordShiftLeft n k v := by
  conv_rhs => rw [← Nat.mod_add_div k n]
  rw [wordShiftLeft_add, wordShiftLeft_mul_self]

private lemma cyclicShiftPerm_pow_val {n : ℕ} [NeZero n] (k : ℕ) (i : Fin n) :
    (((TauCeti.cyclicShiftPerm n) ^ k) i : ℕ) = ((i : ℕ) + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, TauCeti.cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
      Nat.add_assoc]

private lemma wordShiftLeft_apply_val {α : Type*} {n : ℕ} (hn : 0 < n) (k : ℕ) (v : Fin n → α)
    (i : Fin n) : wordShiftLeft n k v i = v ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩ := by
  have : NeZero n := ⟨hn.ne'⟩; exact congrArg v (Fin.ext (cyclicShiftPerm_pow_val k i))

private lemma wordRotate_eq_iff_wordShiftLeft {α : Type*} {n k : ℕ} {u v : Fin n → α} :
    wordRotate n k u = v ↔ u = wordShiftLeft n k v :=
  ⟨fun h ↦ h ▸ (wordShiftLeft_wordRotate n k u).symm, fun h ↦ h ▸ wordRotate_wordShiftLeft n k v⟩

private lemma necklace_mk_eq_mk_iff_wordShiftLeft {α : Type*} {n : ℕ} {u v : Fin n → α} :
    Necklace.mk u = Necklace.mk v ↔ ∃ k : ℕ, wordShiftLeft n k u = v := by
  rw [eq_comm, Necklace.mk_eq_mk_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, (wordRotate_eq_iff_wordShiftLeft.mp hk).symm⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, wordRotate_eq_iff_wordShiftLeft.mpr hk.symm⟩⟩

private lemma wordRotate_eq_self_iff_wordShiftLeft {α : Type*} {n d : ℕ} {v : Fin n → α} :
    wordRotate n d v = v ↔ wordShiftLeft n d v = v := by
  rw [wordRotate_eq_iff_wordShiftLeft, eq_comm]

private lemma mod_mul_div_eq_div_mod {M L : ℕ} (hM : 0 < M) (hL : 0 < L) (x : ℕ) :
    (x % (M * L)) / L = (x / L) % M := by
  have hx : x = x % (M * L) + L * (M * (x / (M * L))) := by
    have h := Nat.div_add_mod x (M * L); linarith [mul_assoc M L (x / (M * L)), mul_comm M L]
  have hr_lt : (x % (M * L)) / L < M :=
    Nat.div_lt_of_lt_mul (by linarith [Nat.mod_lt x (Nat.mul_pos hM hL), mul_comm L M])
  conv_rhs => rw [hx]
  rw [Nat.add_mul_div_left _ _ hL, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt]

private lemma add_block_mod_div {M L x : ℕ} (hM : 0 < M) (hL : 0 < L) :
    ((x + L) % (M * L)) % L = x % L ∧ ((x + L) % (M * L)) / L = (x / L + 1) % M :=
  ⟨by rw [Nat.mod_mod_of_dvd _ (dvd_mul_left L M), Nat.add_mod_right],
    by rw [mod_mul_div_eq_div_mod hM hL, Nat.add_div_right _ hL]⟩

end InternalShift

section BasicDefs

/-- A sequence `S : Fin N → ZMod m` is a **self-dual sequence** over `ZMod m` if adding the
all-ones vector `1` produces a sequence in the same cyclic-rotation necklace class as `S`. -/
def IsSelfDualSequence {N : ℕ} (m : ℕ) (S : Fin N → ZMod m) : Prop :=
  Necklace.mk (fun j ↦ S j + 1) = Necklace.mk S

/-- Defining equation for `IsSelfDualSequence`. -/
theorem isSelfDualSequence_def {N : ℕ} (m : ℕ) (S : Fin N → ZMod m) :
    IsSelfDualSequence m S = (Necklace.mk (fun j ↦ S j + 1) = Necklace.mk S) := by rfl

/-- Necklace equivalence characterization of `IsSelfDualSequence`. -/
@[simp, grind =]
theorem isSelfDualSequence_iff {N m : ℕ} {S : Fin N → ZMod m} :
    IsSelfDualSequence m S ↔ Necklace.mk (fun j ↦ S j + 1) = Necklace.mk S := by rfl

private lemma isSelfDualSequence_of_wordRotate {N m : ℕ} {S : Fin N → ZMod m}
    (hS : IsSelfDualSequence m S) (k : ℕ) : IsSelfDualSequence m (wordRotate N k S) := by
  rw [isSelfDualSequence_iff] at hS ⊢
  have hcomm : (fun j ↦ wordRotate N k S j + 1) = wordRotate N k (fun j ↦ S j + 1) := rfl
  rw [hcomm, Necklace.mk_wordRotate, hS, Necklace.mk_wordRotate]

/-- Cyclic rotation preserves self-duality of a sequence. -/
theorem IsSelfDualSequence.wordRotate {N m : ℕ} {S : Fin N → ZMod m}
    (hS : IsSelfDualSequence m S) (k : ℕ) : IsSelfDualSequence m (wordRotate N k S) :=
  isSelfDualSequence_of_wordRotate hS k

/-- Cyclic rotation preserves `IsSelfDualSequence` in both directions. -/
theorem isSelfDualSequence_wordRotate_iff {N m : ℕ} (k : ℕ) (S : Fin N → ZMod m) :
    IsSelfDualSequence m (wordRotate N k S) ↔ IsSelfDualSequence m S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.wordRotate k⟩
  cases N with
  | zero => rwa [Subsingleton.elim (wordRotate 0 k S) S] at h
  | succ N' =>
    rw [← wordRotate_mod (N' + 1) k] at h
    have hrot := h.wordRotate ((N' + 1) - k % (N' + 1))
    rwa [← wordRotate_add, Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt k (Nat.succ_pos N'))),
      wordRotate_self] at hrot

/-- The canonical length-`(m * L)` block extension `[X, X + 1, …, X + (m - 1)]` of a word
`X : Fin L → ZMod m`. -/
def sdsExtend {L : ℕ} (m : ℕ) (X : Fin L → ZMod m) : Fin (m * L) → ZMod m :=
  fun j ↦ if hL : 0 < L then X ⟨j.val % L, Nat.mod_lt _ hL⟩ + ((j.val / L : ℕ) : ZMod m) else 0

/-- Defining equation for `sdsExtend`. -/
theorem sdsExtend_def {L : ℕ} (m : ℕ) (X : Fin L → ZMod m) :
    sdsExtend m X = fun j ↦
      if hL : 0 < L then X ⟨j.val % L, Nat.mod_lt _ hL⟩ + ((j.val / L : ℕ) : ZMod m) else 0 := by
          rfl

/-- Coordinate evaluation of `sdsExtend`. -/
@[simp, grind =]
theorem sdsExtend_apply {L : ℕ} (m : ℕ) (X : Fin L → ZMod m) (j : Fin (m * L)) :
    sdsExtend m X j =
      if hL : 0 < L then X ⟨j.val % L, Nat.mod_lt _ hL⟩ + ((j.val / L : ℕ) : ZMod m) else 0 := by
          rfl

/-- Coordinate evaluation of `sdsExtend` when `0 < L`. -/
theorem sdsExtend_apply_of_pos {L : ℕ} (hL : 0 < L) (m : ℕ) (X : Fin L → ZMod m)
    (j : Fin (m * L)) :
    sdsExtend m X j = X ⟨j.val % L, Nat.mod_lt _ hL⟩ + ((j.val / L : ℕ) : ZMod m) := by
  simp [sdsExtend_apply, hL]

private lemma wordShiftLeft_sdsExtend {L m : ℕ} (hm : 0 < m) (hL : 0 < L) (X : Fin L → ZMod m) :
    wordShiftLeft (m * L) L (sdsExtend m X) = fun j ↦ sdsExtend m X j + 1 := by
  ext j; rw [wordShiftLeft_apply_val (Nat.mul_pos hm hL), sdsExtend_apply_of_pos hL,
    sdsExtend_apply_of_pos hL]
  obtain ⟨hmod, hdiv⟩ := add_block_mod_div (x := j.val) hm hL
  have hfin : (⟨((j.val + L) % (m * L)) % L, Nat.mod_lt _ hL⟩ : Fin L) =
      ⟨j.val % L, Nat.mod_lt _ hL⟩ := Fin.ext hmod
  simp only [hfin, hdiv, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one, add_assoc]

private lemma wordShiftLeft_mul_sdsExtend {L m : ℕ} (hm : 0 < m) (hL : 0 < L)
    (X : Fin L → ZMod m) (q : ℕ) :
    wordShiftLeft (m * L) (q * L) (sdsExtend m X) = fun j ↦ sdsExtend m X j + (q : ZMod m) := by
  induction q with
  | zero => ext j; simp [wordShiftLeft_zero]
  | succ q ih =>
    rw [Nat.succ_mul, Nat.add_comm, wordShiftLeft_add, ih]
    ext j; change wordShiftLeft (m * L) L (sdsExtend m X) j + (q : ZMod m) = _
    rw [wordShiftLeft_sdsExtend hm hL X]; push_cast; ring

/-- For every `m` and seed word `X : Fin L → ZMod m`, `sdsExtend m X` is a self-dual sequence. -/
theorem isSelfDualSequence_sdsExtend {L : ℕ} (m : ℕ) (X : Fin L → ZMod m) :
    IsSelfDualSequence m (sdsExtend m X) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [isSelfDualSequence_iff]; congr 1; ext j; exact Fin.elim0 (Nat.zero_mul L ▸ j)
  · rcases Nat.eq_zero_or_pos L with rfl | hL
    · rw [isSelfDualSequence_iff]; congr 1; ext j; exact Fin.elim0 j
    · rw [isSelfDualSequence_iff, eq_comm, necklace_mk_eq_mk_iff_wordShiftLeft]
      exact ⟨L, wordShiftLeft_sdsExtend hm hL X⟩

/-- When `0 < m`, `sdsExtend m` is injective because its first `L` entries recover `X`. -/
theorem sdsExtend_injective {L m : ℕ} (hm : 0 < m) :
    Function.Injective (sdsExtend m : (Fin L → ZMod m) → Fin (m * L) → ZMod m) := by
  intro X₁ X₂ h; ext r
  have hL : 0 < L := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 r)
  have hj := congr_fun h ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_mul_of_pos_left L hm)⟩
  rw [sdsExtend_apply_of_pos hL, sdsExtend_apply_of_pos hL] at hj
  simpa [Nat.mod_eq_of_lt r.isLt, Nat.div_eq_of_lt r.isLt] using hj

private lemma eq_sdsExtend_of_wordShiftLeft {L m : ℕ} (hm : 0 < m) (hL : 0 < L)
    {S : Fin (m * L) → ZMod m} (hS : wordShiftLeft (m * L) L S = fun j ↦ S j + 1) :
    S = sdsExtend m (fun r : Fin L ↦
      S ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_mul_of_pos_left L hm)⟩) := by
  have hmL : 0 < m * L := Nat.mul_pos hm hL
  have hiter : ∀ q : ℕ, wordShiftLeft (m * L) (q * L) S = fun j ↦ S j + (q : ZMod m) := fun q ↦ by
    induction q with
    | zero => ext j; simp [wordShiftLeft_zero]
    | succ q ih =>
      rw [Nat.succ_mul, Nat.add_comm, wordShiftLeft_add, ih]
      ext j; change wordShiftLeft (m * L) L S j + (q : ZMod m) = _
      rw [hS]; push_cast; ring
  ext j; rw [sdsExtend_apply_of_pos hL]
  have hj_eq := congr_fun (hiter (j.val / L))
    ⟨j.val % L, lt_of_lt_of_le (Nat.mod_lt _ hL) (Nat.le_mul_of_pos_left L hm)⟩
  rw [wordShiftLeft_apply_val hmL] at hj_eq
  have hsum : j.val % L + j.val / L * L = j.val := by
    have := Nat.div_add_mod j.val L; linarith [mul_comm L (j.val / L)]
  have hfin : (⟨(j.val % L + j.val / L * L) % (m * L), Nat.mod_lt _ hmL⟩ : Fin (m * L)) = j :=
    Fin.ext (by dsimp only; rw [hsum, Nat.mod_eq_of_lt j.isLt])
  rwa [hfin] at hj_eq

end BasicDefs

section Periodicity

private lemma wordRotate_of_gcd_dvd {α : Type*} {N d M : ℕ} (hN : 0 < N) {S : Fin N → α}
    (hrot : wordRotate N d S = S) (hdvd : Nat.gcd N d ∣ M) : wordRotate N M S = S := by
  have : NeZero N := ⟨hN.ne'⟩
  rw [wordRotate_eq_self_iff_mod_gcd] at hrot
  rw [wordRotate_eq_self_iff_wordShiftLeft]; ext k; rw [wordShiftLeft_apply_val hN]
  have hmod : ((k.val + M) % N) % Nat.gcd N d = k.val % Nat.gcd N d := by
    rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left N d), Nat.add_mod,
      Nat.dvd_iff_mod_eq_zero.mp hdvd, add_zero, Nat.mod_mod]
  rw [hrot ⟨(k.val + M) % N, Nat.mod_lt _ hN⟩, hrot k]; exact congrArg S (Fin.ext hmod)

private lemma hasMinimalPeriod_sdsExtend_of_mul_eq_pow {p L m : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hL : 0 < L) (hpow : p * L = p ^ m) (X : Fin L → ZMod p) :
    ∀ d : ℕ, 0 < d → d < p * L → wordRotate (p * L) d (sdsExtend p X) ≠ sdsExtend p X := by
  have hp : p.Prime := Fact.out
  have hmL : 0 < p * L := Nat.mul_pos hp.pos hL
  intro d hd0 hd hrot
  have hdvd_pm : Nat.gcd (p * L) d ∣ p ^ m := hpow ▸ Nat.gcd_dvd_left _ _
  rcases (Nat.dvd_prime_pow hp).mp hdvd_pm with ⟨t, _, hgt⟩
  have hle : Nat.gcd (p * L) d ≤ d := Nat.le_of_dvd hd0 (Nat.gcd_dvd_right _ _)
  have ht_lt : t < m := by
    by_contra hge; have htm : t = m := by omega
    rw [hgt, htm, ← hpow] at hle; omega
  have hLp : L = p ^ (m - 1) := Nat.mul_left_cancel hp.pos
    (by rw [hpow, mul_comm, ← pow_succ, Nat.sub_add_cancel hm])
  have hrotL := wordRotate_of_gcd_dvd (M := L) hmL hrot
    (by rw [hgt, hLp]; exact Nat.pow_dvd_pow p (by omega))
  rw [wordRotate_eq_self_iff_wordShiftLeft, wordShiftLeft_sdsExtend hp.pos hL X] at hrotL
  have h0 := congr_fun hrotL ⟨0, hmL⟩; simp at h0

/-- Every canonical block extension `sdsExtend p X` over a prime alphabet `ZMod p` with
`X : Fin (p ^ (n - 1)) → ZMod p` (`1 ≤ n`) has minimal cyclic period `p * p ^ (n - 1) = p ^ n`. -/
theorem hasMinimalPeriod_sdsExtend_prime_pow (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n)
    (X : Fin (p ^ (n - 1)) → ZMod p) :
    ∀ d : ℕ, 0 < d → d < p * p ^ (n - 1) →
      wordRotate (p * p ^ (n - 1)) d (sdsExtend p X) ≠ sdsExtend p X := by
  have hp : p.Prime := Fact.out
  exact hasMinimalPeriod_sdsExtend_of_mul_eq_pow hn (pow_pos hp.pos _)
    (by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn]) X

/-- Every self-dual sequence of prime length `p` over `ZMod p` unconditionally has minimal
cyclic period `p`. -/
theorem hasMinimalPeriod_of_isSelfDualSequence_prime (p : ℕ) [Fact p.Prime]
    {S : Fin p → ZMod p} (hS : IsSelfDualSequence p S) :
    ∀ d : ℕ, 0 < d → d < p → wordRotate p d S ≠ S := by
  have hp : p.Prime := Fact.out
  intro d hd0 hd hrot
  have hg1 : Nat.gcd p d = 1 := by
    rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left p d) with h1 | hself
    · exact h1
    · have := Nat.le_of_dvd hd0 (Nat.gcd_dvd_right p d); omega
  have hrot1 : wordShiftLeft p 1 S = S :=
    wordRotate_eq_self_iff_wordShiftLeft.mp (wordRotate_of_gcd_dvd hp.pos hrot (by rw [hg1]))
  have hconst : ∀ k : ℕ, wordShiftLeft p k S = S := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.add_comm, wordShiftLeft_add, ih, hrot1]
  rcases necklace_mk_eq_mk_iff_wordShiftLeft.mp (eq_comm.mp (isSelfDualSequence_iff.mp hS)) with
    ⟨k, hk⟩
  rw [hconst k] at hk; have h0 := congr_fun hk ⟨0, hp.pos⟩; simp at h0

/-- Over a prime field `ZMod p` (`1 ≤ n`), a self-dual sequence `S : Fin (p ^ n) → ZMod p` that
is not invariant under `p ^ (n - 1)`-step rotation has minimal cyclic period `p ^ n` and admits
an explicit nonzero block-affine decomposition
`j ↦ X (j % p ^ (n - 1)) + c * (j / p ^ (n - 1))` (`c ≠ 0`). -/
theorem hasMinimalPeriod_of_isSelfDualSequence_prime_pow (p : ℕ) [Fact p.Prime] {n : ℕ}
    (hn : 1 ≤ n) {S : Fin (p ^ n) → ZMod p} (hS : IsSelfDualSequence p S)
    (hnp : wordRotate (p ^ n) (p ^ (n - 1)) S ≠ S) :
    (∀ d : ℕ, 0 < d → d < p ^ n → wordRotate (p ^ n) d S ≠ S) ∧
      ∃ (c : ZMod p) (X : Fin (p ^ (n - 1)) → ZMod p),
        c ≠ 0 ∧ Necklace.mk S = Necklace.mk (fun j : Fin (p ^ n) ↦
          X ⟨j.val % p ^ (n - 1), Nat.mod_lt _ (pow_pos (Fact.out : p.Prime).pos _)⟩ +
            c * ((j.val / p ^ (n - 1) : ℕ) : ZMod p)) := by
  have hp : p.Prime := Fact.out
  let L := p ^ (n - 1)
  have hL : 0 < L := pow_pos hp.pos _
  have hN : 0 < p ^ n := pow_pos hp.pos n
  have hpow : p * L = p ^ n := by dsimp [L]; rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn]
  have hmin : ∀ d : ℕ, 0 < d → d < p ^ n → wordRotate (p ^ n) d S ≠ S := by
    intro d hd0 hd hrot
    rcases (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p ^ n) d) with ⟨t, _, hgt⟩
    have hle := Nat.le_of_dvd hd0 (Nat.gcd_dvd_right (p ^ n) d)
    have ht_lt : t < n := by
      by_contra hge; have htn : t = n := by omega
      rw [hgt, htn] at hle; omega
    exact hnp (wordRotate_of_gcd_dvd hN hrot (hgt ▸ Nat.pow_dvd_pow p (by omega)))
  refine ⟨hmin, ?_⟩
  rcases necklace_mk_eq_mk_iff_wordShiftLeft.mp (eq_comm.mp (isSelfDualSequence_iff.mp hS)) with
    ⟨k₀, hk₀⟩
  let k := k₀ % p ^ n
  have hk : wordShiftLeft (p ^ n) k S = fun j ↦ S j + 1 := by dsimp [k]; rwa [wordShiftLeft_mod]
  have hiter : ∀ m : ℕ, wordShiftLeft (p ^ n) (m * k) S = fun j ↦ S j + (m : ZMod p) := fun m ↦ by
    induction m with
    | zero => ext j; simp [wordShiftLeft_zero]
    | succ m ih =>
      rw [Nat.succ_mul, Nat.add_comm, wordShiftLeft_add, ih]
      ext j; change wordShiftLeft (p ^ n) k S j + (m : ZMod p) = _; rw [hk]; push_cast; ring
  have hpk : wordShiftLeft (p ^ n) (p * k) S = S := by
    ext j; simpa [ZMod.natCast_self] using congr_fun (hiter p) j
  have hpk_mod : (p * k) % p ^ n = 0 := by
    by_contra hne
    exact hmin _ (Nat.pos_of_ne_zero hne) (Nat.mod_lt _ hN)
      (wordRotate_eq_self_iff_wordShiftLeft.mpr ((wordShiftLeft_mod _ _ _).trans hpk))
  rcases (Nat.mul_dvd_mul_iff_left hp.pos).mp (hpow.symm ▸ Nat.dvd_of_mod_eq_zero hpk_mod) with
    ⟨q, hkq⟩
  have hkq' : k = q * L := by linarith
  have hk_lt : k < p * L := hpow.symm ▸ Nat.mod_lt _ hN
  have hq_lt : q < p := by
    by_contra hge; have := Nat.mul_le_mul_right L (show p ≤ q by omega); omega
  have hq_pos : 0 < q := by
    by_contra hle; have hq0 : q = 0 := by omega
    rw [hq0, zero_mul] at hkq'; rw [hkq', wordShiftLeft_zero] at hk
    have h0 := congr_fun hk ⟨0, hN⟩; simp at h0
  have hq_ne_zero : (q : ZMod p) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff q p).not.mpr (Nat.not_dvd_of_pos_of_lt hq_pos hq_lt)
  let c : ZMod p := (q : ZMod p)⁻¹
  let a : ℕ := c.val
  have haq_cast : ((a * q : ℕ) : ZMod p) = 1 := by
    dsimp [a, c]; rw [Nat.cast_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ hq_ne_zero]
  have haq_mod : (a * q) % p = 1 := by
    have hval := congrArg ZMod.val haq_cast; rwa [ZMod.val_natCast, ZMod.val_one p] at hval
  have haq_eq : a * q = p * ((a * q) / p) + 1 := by have := Nat.div_add_mod (a * q) p; omega
  have hshiftL : wordShiftLeft (p ^ n) L S = fun j ↦ S j + c := by
    have ha_iter := hiter a
    have hak : a * k = p ^ n * ((a * q) / p) + L := by
      calc a * k = (a * q) * L := by rw [hkq']; ring
        _ = (p * ((a * q) / p) + 1) * L := by conv_lhs => rw [haq_eq]
        _ = (p * L) * ((a * q) / p) + L := by ring
        _ = p ^ n * ((a * q) / p) + L := by rw [hpow]
    rw [hak, Nat.add_comm, wordShiftLeft_add, wordShiftLeft_mul_self] at ha_iter
    simpa [a, ZMod.natCast_zmod_val] using ha_iter
  have hshift_mulL : ∀ b : ℕ,
      wordShiftLeft (p ^ n) (b * L) S = fun j ↦ S j + c * (b : ZMod p) := fun b ↦ by
    induction b with
    | zero => ext j; simp [wordShiftLeft_zero]
    | succ b ih =>
      rw [Nat.succ_mul, Nat.add_comm, wordShiftLeft_add, ih]
      ext j; change wordShiftLeft (p ^ n) L S j + c * (b : ZMod p) = _
      rw [hshiftL]; push_cast; ring
  have hL_le : L ≤ p ^ n := hpow ▸ Nat.le_mul_of_pos_left L hp.pos
  refine ⟨c, fun r ↦ S ⟨r.val, lt_of_lt_of_le r.isLt hL_le⟩, inv_ne_zero hq_ne_zero, ?_⟩
  congr 1; ext j
  have hj_eq := congr_fun (hshift_mulL (j.val / L))
    ⟨j.val % L, lt_of_lt_of_le (Nat.mod_lt _ hL) hL_le⟩
  rw [wordShiftLeft_apply_val hN] at hj_eq
  have hsum : j.val % L + j.val / L * L = j.val := by
    have := Nat.div_add_mod j.val L; linarith [mul_comm L (j.val / L)]
  have hfin : (⟨(j.val % L + j.val / L * L) % p ^ n, Nat.mod_lt _ hN⟩ : Fin (p ^ n)) = j :=
    Fin.ext (by dsimp only; rw [hsum, Nat.mod_eq_of_lt j.isLt])
  rw [hfin] at hj_eq; dsimp only [L] at hj_eq ⊢; exact hj_eq

/-- Sharpness witness at `(p, n) = (3, 2)`: the periodic word `j ↦ (j : ZMod 3)` of length `9`
is a self-dual sequence (`IsSelfDualSequence 3 S`), yet is fixed by `3`-step cyclic rotation
(`wordRotate 9 3 S = S`), demonstrating that `wordRotate (p ^ n) (p ^ (n - 1)) S ≠ S` cannot be
omitted for `n ≥ 2`. -/
theorem exists_isSelfDualSequence_not_minimalPeriod_three_two :
    ∃ S : Fin (3 ^ 2) → ZMod 3, IsSelfDualSequence 3 S ∧ wordRotate (3 ^ 2) 3 S = S := by
  refine ⟨fun j ↦ (j.val : ZMod 3), ?_, by ext j; fin_cases j <;> decide⟩
  rw [isSelfDualSequence_iff, eq_comm, necklace_mk_eq_mk_iff_wordShiftLeft]
  exact ⟨1, by ext j; fin_cases j <;> decide⟩

end Periodicity

section Enumeration

private lemma le_pow_pred_of_two_le {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) : n ≤ p ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn; simp only [Nat.add_sub_cancel]
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simpa using hp
    | succ m' =>
      calc m' + 1 + 1 + 1 ≤ 2 * (m' + 1 + 1) := by omega
        _ ≤ p * p ^ (m' + 1) := Nat.mul_le_mul hp ih
        _ = p ^ (m' + 1 + 1) := by rw [← pow_succ']

private noncomputable def sdsExtendFiberEquiv {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    (X₀ : Fin (p ^ (n - 1)) → ZMod p) :
    Fin (p * p ^ (n - 1)) ≃
      {X : Fin (p ^ (n - 1)) → ZMod p //
        Necklace.mk (sdsExtend p X) = Necklace.mk (sdsExtend p X₀)} := by
  have hp : p.Prime := Fact.out
  let L := p ^ (n - 1)
  have hL : 0 < L := pow_pos hp.pos _
  have hmL : 0 < p * L := Nat.mul_pos hp.pos hL
  have hL_le : L ≤ p * L := Nat.le_mul_of_pos_left L hp.pos
  let toX : Fin (p * L) → Fin L → ZMod p := fun k r ↦
    wordShiftLeft (p * L) k.val (sdsExtend p X₀) ⟨r.val, lt_of_lt_of_le r.isLt hL_le⟩
  have htoX_ext : ∀ k : Fin (p * L),
      sdsExtend p (toX k) = wordShiftLeft (p * L) k.val (sdsExtend p X₀) := fun k ↦ by
    symm; apply eq_sdsExtend_of_wordShiftLeft hp.pos hL
    rw [← wordShiftLeft_add, Nat.add_comm, wordShiftLeft_add,
      wordShiftLeft_sdsExtend hp.pos hL X₀]; rfl
  have htoX_mem : ∀ k : Fin (p * L),
      Necklace.mk (sdsExtend p (toX k)) = Necklace.mk (sdsExtend p X₀) := fun k ↦ by
    rw [htoX_ext k, eq_comm, necklace_mk_eq_mk_iff_wordShiftLeft]; exact ⟨k.val, rfl⟩
  refine Equiv.ofBijective (fun k ↦ ⟨toX k, htoX_mem k⟩) ⟨?_, ?_⟩
  · intro k₁ k₂ heq
    have hval : toX k₁ = toX k₂ := Subtype.ext_iff.mp heq
    have hshift : wordShiftLeft (p * L) k₁.val (sdsExtend p X₀) =
        wordShiftLeft (p * L) k₂.val (sdsExtend p X₀) := by rw [← htoX_ext k₁, ← htoX_ext k₂, hval]
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · rw [← Nat.add_sub_of_le hlt.le, wordShiftLeft_add] at hshift
      have hfix := congrArg (wordRotate (p * L) k₁.val) hshift
      rw [wordRotate_wordShiftLeft, wordRotate_wordShiftLeft] at hfix
      exact hasMinimalPeriod_sdsExtend_prime_pow p hn X₀ (k₂.val - k₁.val) (Nat.sub_pos_of_lt hlt)
        (lt_of_le_of_lt (Nat.sub_le _ _) k₂.isLt)
        (wordRotate_eq_self_iff_wordShiftLeft.mpr hfix.symm)
    · rw [← Nat.add_sub_of_le hgt.le, wordShiftLeft_add] at hshift
      have hfix := congrArg (wordRotate (p * L) k₂.val) hshift
      rw [wordRotate_wordShiftLeft, wordRotate_wordShiftLeft] at hfix
      exact hasMinimalPeriod_sdsExtend_prime_pow p hn X₀ (k₁.val - k₂.val) (Nat.sub_pos_of_lt hgt)
        (lt_of_le_of_lt (Nat.sub_le _ _) k₁.isLt) (wordRotate_eq_self_iff_wordShiftLeft.mpr hfix)
  · rintro ⟨X, hX⟩
    rcases necklace_mk_eq_mk_iff_wordShiftLeft.mp hX.symm with ⟨m, hm⟩
    let k : Fin (p * L) := ⟨m % (p * L), Nat.mod_lt _ hmL⟩
    exact ⟨k, Subtype.ext (sdsExtend_injective hp.pos
      ((htoX_ext k).trans ((wordShiftLeft_mod _ _ _).trans hm)))⟩

/-- The number of distinct canonical self-dual necklaces
`Necklace.mk (sdsExtend p X)` of period `p ^ n` over `ZMod p` (`p` prime, `1 ≤ n`) is
`p ^ (p ^ (n - 1) - n)`. -/
theorem card_canonicalSDSNecklaces_prime_pow (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (Set.range (fun X : Fin (p ^ (n - 1)) → ZMod p ↦
      Necklace.mk (sdsExtend p X))) = p ^ (p ^ (n - 1) - n) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let L := p ^ (n - 1)
  let f : (Fin L → ZMod p) → Necklace (ZMod p) (p * L) := fun X ↦ Necklace.mk (sdsExtend p X)
  have hpow : p * L = p ^ n := by dsimp [L]; rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn]
  have hfiber : ∀ y ∈ univ.image f, (univ.filter (fun X ↦ f X = y)).card = p ^ n := by
    intro y hy; rcases mem_image.mp hy with ⟨X₀, -, rfl⟩
    have hcard_sub : Fintype.card {X : Fin L → ZMod p // f X = f X₀} = p * L := by
      rw [← Fintype.card_congr (sdsExtendFiberEquiv hn X₀), Fintype.card_fin]
    rw [Fintype.card_subtype] at hcard_sub; exact hcard_sub.trans hpow
  have hsum : (univ : Finset (Fin L → ZMod p)).card =
      ∑ y ∈ univ.image f, (univ.filter (fun X ↦ f X = y)).card := by
    rw [← card_biUnion]
    · congr 1; ext X; simp
    · intro y₁ _ y₂ _ hne; exact Finset.disjoint_filter.mpr fun X _ h1 h2 ↦ hne (h1.symm.trans h2)
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, Finset.card_univ,
    Fintype.card_fun, ZMod.card, Fintype.card_fin, ← Set.toFinset_range,
    Set.toFinset_card] at hsum
  have hsplit : p ^ L = p ^ (L - n) * p ^ n := by
    rw [← pow_add, Nat.sub_add_cancel (le_pow_pred_of_two_le hp.two_le hn)]
  rw [hsplit] at hsum; exact Nat.mul_right_cancel (pow_pos hp.pos n) hsum.symm

end Enumeration

section PolyDiffLift

/-- The binomial polynomial-difference lift of `Z`, `Y₁, …, Y_{p-2}`, and `X` of block length `L`
into a word of length `p * L` over `ZMod p`, whose `k`-th block (`0 ≤ k < p`) equals
`Z + ∑_{i=1}^{\min(k, p-2)} C(k, i) Y_i + [k = p - 1] X`. -/
def polyDiffLift (p L : ℕ) (Z : Fin L → ZMod p)
    (Y : Fin (p - 2) → Fin L → ZMod p) (X : Fin L → ZMod p) : Fin (p * L) → ZMod p :=
  fun j ↦ if hL : 0 < L then
    Z ⟨j.val % L, Nat.mod_lt _ hL⟩ +
      (∑ i ∈ Finset.filter (fun i : Fin (p - 2) ↦ i.val + 1 ≤ j.val / L) Finset.univ,
        (Nat.choose (j.val / L) (i.val + 1) : ZMod p) * Y i ⟨j.val % L, Nat.mod_lt _ hL⟩) +
      if j.val / L = p - 1 then X ⟨j.val % L, Nat.mod_lt _ hL⟩ else 0
  else 0

/-- Defining equation for `polyDiffLift`. -/
theorem polyDiffLift_def (p L : ℕ) (Z : Fin L → ZMod p)
    (Y : Fin (p - 2) → Fin L → ZMod p) (X : Fin L → ZMod p) :
    polyDiffLift p L Z Y X = fun j ↦ if hL : 0 < L then
      Z ⟨j.val % L, Nat.mod_lt _ hL⟩ +
        (∑ i ∈ Finset.filter (fun i : Fin (p - 2) ↦ i.val + 1 ≤ j.val / L) Finset.univ,
          (Nat.choose (j.val / L) (i.val + 1) : ZMod p) * Y i ⟨j.val % L, Nat.mod_lt _ hL⟩) +
        if j.val / L = p - 1 then X ⟨j.val % L, Nat.mod_lt _ hL⟩ else 0
    else 0 := by rfl

/-- Coordinate evaluation of `polyDiffLift`. -/
@[simp, grind =]
theorem polyDiffLift_apply (p L : ℕ) (Z : Fin L → ZMod p)
    (Y : Fin (p - 2) → Fin L → ZMod p) (X : Fin L → ZMod p) (j : Fin (p * L)) :
    polyDiffLift p L Z Y X j = if hL : 0 < L then
      Z ⟨j.val % L, Nat.mod_lt _ hL⟩ +
        (∑ i ∈ Finset.filter (fun i : Fin (p - 2) ↦ i.val + 1 ≤ j.val / L) Finset.univ,
          (Nat.choose (j.val / L) (i.val + 1) : ZMod p) * Y i ⟨j.val % L, Nat.mod_lt _ hL⟩) +
        if j.val / L = p - 1 then X ⟨j.val % L, Nat.mod_lt _ hL⟩ else 0
    else 0 := by rfl

private lemma polyDiffLift_apply_unfiltered {p L : ℕ} (hL : 0 < L) (Z : Fin L → ZMod p)
    (Y : Fin (p - 2) → Fin L → ZMod p) (X : Fin L → ZMod p) (j : Fin (p * L)) :
    polyDiffLift p L Z Y X j = Z ⟨j.val % L, Nat.mod_lt _ hL⟩ +
      (∑ i : Fin (p - 2), (Nat.choose (j.val / L) (i.val + 1) : ZMod p) *
        Y i ⟨j.val % L, Nat.mod_lt _ hL⟩) +
      if j.val / L = p - 1 then X ⟨j.val % L, Nat.mod_lt _ hL⟩ else 0 := by
  simp only [polyDiffLift_apply, hL, ↓reduceDIte]; congr 2; symm
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun i : Fin (p - 2) ↦ i.val + 1 ≤ j.val / L)]
  have hzero : ∑ i ∈ univ.filter (fun i : Fin (p - 2) ↦ ¬(i.val + 1 ≤ j.val / L)),
      (Nat.choose (j.val / L) (i.val + 1) : ZMod p) * Y i ⟨j.val % L, Nat.mod_lt _ hL⟩ = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge (Finset.mem_filter.mp hi).2)]
  rw [hzero, add_zero]

/-- The canonical self-dual extension of `polyDiffLift p L Z Y X` to a sequence of length
`p * (p * L)` over `ZMod p`. -/
def sdsPolyDiffLift (p L : ℕ) (Z : Fin L → ZMod p)
    (Y : Fin (p - 2) → Fin L → ZMod p) (X : Fin L → ZMod p) : Fin (p * (p * L)) → ZMod p :=
  sdsExtend p (polyDiffLift p L Z Y X)

/-- Defining equation for `sdsPolyDiffLift`. -/
theorem sdsPolyDiffLift_def (p L : ℕ) (Z : Fin L → ZMod p)
    (Y : Fin (p - 2) → Fin L → ZMod p) (X : Fin L → ZMod p) :
    sdsPolyDiffLift p L Z Y X = sdsExtend p (polyDiffLift p L Z Y X) := by rfl

/-- Coordinate evaluation of `sdsPolyDiffLift`. -/
@[simp, grind =]
theorem sdsPolyDiffLift_apply (p L : ℕ) (Z : Fin L → ZMod p)
    (Y : Fin (p - 2) → Fin L → ZMod p) (X : Fin L → ZMod p) (j : Fin (p * (p * L))) :
    sdsPolyDiffLift p L Z Y X j = sdsExtend p (polyDiffLift p L Z Y X) j := by rfl

/-- For all `p`, `L`, `Z`, `Y`, and `X`, `sdsPolyDiffLift p L Z Y X` is a self-dual sequence. -/
theorem isSelfDualSequence_sdsPolyDiffLift (p L : ℕ) (Z : Fin L → ZMod p)
    (Y : Fin (p - 2) → Fin L → ZMod p) (X : Fin L → ZMod p) :
    IsSelfDualSequence p (sdsPolyDiffLift p L Z Y X) := by
  rw [sdsPolyDiffLift_def]; exact isSelfDualSequence_sdsExtend p (polyDiffLift p L Z Y X)

private def fwdDiff {R : Type*} [AddCommGroup R] (g : ℕ → R) : ℕ → R := fun m ↦ g (m + 1) - g m

private lemma fwdDiff_iter_add {R : Type*} [AddCommGroup R] (d : ℕ) (g₁ g₂ : ℕ → R) :
    (fwdDiff^[d]) (fun m ↦ g₁ m + g₂ m) = fun m ↦ (fwdDiff^[d]) g₁ m + (fwdDiff^[d]) g₂ m := by
  induction d generalizing g₁ g₂ with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hstep : fwdDiff (fun m ↦ g₁ m + g₂ m) = fun m ↦ fwdDiff g₁ m + fwdDiff g₂ m := by
      ext m; dsimp [fwdDiff]; abel
    rw [hstep, ih]

private lemma fwdDiff_iter_zero {R : Type*} [AddCommGroup R] (d : ℕ) :
    (fwdDiff^[d]) (fun _ : ℕ ↦ (0 : R)) = fun _ ↦ 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    have h0 : fwdDiff (fun _ : ℕ ↦ (0 : R)) = fun _ ↦ 0 := by ext m; simp [fwdDiff]
    rw [h0, ih]

private lemma fwdDiff_iter_const_of_pos {R : Type*} [AddCommGroup R] {d : ℕ} (hd : 0 < d)
    (c : R) : (fwdDiff^[d]) (fun _ : ℕ ↦ c) = fun _ ↦ 0 := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [Function.iterate_succ_apply]
  have hc : fwdDiff (fun _ : ℕ ↦ c) = fun _ ↦ 0 := by ext m; simp [fwdDiff]
  rw [hc, fwdDiff_iter_zero]

private lemma fwdDiff_iter_sum {R ι : Type*} [AddCommGroup R] (d : ℕ) (s : Finset ι)
    (f : ι → ℕ → R) :
    (fwdDiff^[d]) (fun m ↦ ∑ i ∈ s, f i m) = fun m ↦ ∑ i ∈ s, (fwdDiff^[d]) (f i) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using fwdDiff_iter_zero (R := R) d
  | @insert a s ha ih =>
    have hins : (fun m ↦ ∑ i ∈ insert a s, f i m) = fun m ↦ f a m + ∑ i ∈ s, f i m := by
      ext m; exact Finset.sum_insert ha
    rw [hins, fwdDiff_iter_add, ih]; ext m; rw [Finset.sum_insert ha]

private lemma fwdDiff_choose_mul {R : Type*} [CommRing R] (c : R) (t : ℕ) :
    fwdDiff (fun m ↦ (Nat.choose m (t + 1) : R) * c) = fun m ↦ (Nat.choose m t : R) * c := by
  ext m; dsimp [fwdDiff]; rw [Nat.choose_succ_succ m t]; push_cast; ring

private lemma fwdDiff_iter_choose_eq_zero {R : Type*} [CommRing R] (c : R) {s d : ℕ}
    (hsd : s < d) : (fwdDiff^[d]) (fun m ↦ (Nat.choose m s : R) * c) = fun _ ↦ 0 := by
  induction d generalizing s with
  | zero => omega
  | succ d ih =>
    cases s with
    | zero =>
      have h0 : (fun m : ℕ ↦ (Nat.choose m 0 : R) * c) = fun _ ↦ c := by ext m; simp
      rw [h0]; exact fwdDiff_iter_const_of_pos (Nat.succ_pos d) c
    | succ t => rw [Function.iterate_succ_apply, fwdDiff_choose_mul]; exact ih (by omega)

private lemma fwdDiff_iter_eq_sum {R : Type*} [CommRing R] (d : ℕ) (g : ℕ → R) (m : ℕ) :
    (fwdDiff^[d]) g m =
      ∑ j ∈ range (d + 1), (-1 : R) ^ (d - j) * (Nat.choose d j : R) * g (m + j) := by
  induction d generalizing g m with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', fwdDiff, ih g (m + 1), ih g m]
    cases d with
    | zero => simp [Finset.sum_range_succ]; ring
    | succ d' =>
      let N := d' + 1
      change (∑ j ∈ range (N + 1), (-1 : R) ^ (N - j) * (N.choose j : R) * g (m + 1 + j)) -
          (∑ j ∈ range (N + 1), (-1 : R) ^ (N - j) * (N.choose j : R) * g (m + j)) =
        ∑ j ∈ range (N + 2), (-1 : R) ^ (N + 1 - j) * ((N + 1).choose j : R) * g (m + j)
      have hlhs1 : ∑ j ∈ range (N + 1), (-1 : R) ^ (N - j) * (N.choose j : R) * g (m + 1 + j) =
          (∑ j ∈ range N, (-1 : R) ^ (N - j) * (N.choose j : R) * g (m + (j + 1))) +
            g (m + (N + 1)) := by
        rw [Finset.sum_range_succ]; simp [Nat.add_assoc, Nat.add_comm 1]
      have hlhs2 : ∑ j ∈ range (N + 1), (-1 : R) ^ (N - j) * (N.choose j : R) * g (m + j) =
          (-1 : R) ^ N * g m + ∑ j ∈ range N,
            (-1 : R) ^ (N - (j + 1)) * (N.choose (j + 1) : R) * g (m + (j + 1)) := by
        rw [Finset.sum_range_succ']; simp [add_comm]
      have hrhs : ∑ j ∈ range (N + 2),
            (-1 : R) ^ (N + 1 - j) * ((N + 1).choose j : R) * g (m + j) =
          (-1 : R) ^ (N + 1) * g m + (∑ j ∈ range N,
            (-1 : R) ^ (N - j) * ((N + 1).choose (j + 1) : R) * g (m + (j + 1))) +
            g (m + (N + 1)) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul,
          Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.choose_zero_right, add_zero]; ring
      rw [hlhs1, hlhs2, hrhs]
      have hmid : ∑ j ∈ range N, ((-1 : R) ^ (N - j) * (N.choose j : R) * g (m + (j + 1)) -
            (-1 : R) ^ (N - (j + 1)) * (N.choose (j + 1) : R) * g (m + (j + 1))) =
          ∑ j ∈ range N, (-1 : R) ^ (N - j) * ((N + 1).choose (j + 1) : R) * g (m + (j + 1)) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hjlt : j < N := Finset.mem_range.mp hj
          have hsub : N - j = (N - (j + 1)) + 1 := by omega
          rw [Nat.choose_succ_succ N j, hsub, pow_succ]; push_cast; ring
      rw [← hmid, Finset.sum_sub_distrib, pow_succ]; ring

private lemma neg_one_pow_prime_zmod {p : ℕ} (hp : p.Prime) : (-1 : ZMod p) ^ p = -1 := by
  rcases hp.eq_two_or_odd' with rfl | hodd; · decide
  exact Odd.neg_one_pow hodd

private lemma neg_one_pow_pred_prime_zmod {p : ℕ} (hp : p.Prime) :
    (-1 : ZMod p) ^ (p - 1) = 1 := by
  rcases hp.eq_two_or_odd' with rfl | ⟨k, hk⟩; · decide
  have h2 : p - 1 = 2 * k := by omega
  rw [h2, pow_mul]; simp

private lemma fwdDiff_iter_prime_zmod {p : ℕ} (hp : p.Prime) (g : ℕ → ZMod p) (m : ℕ) :
    (fwdDiff^[p]) g m = g (m + p) - g m := by
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  rw [fwdDiff_iter_eq_sum]
  have hrange : range (p + 1) = range (q + 1 + 1) := by rw [hq]
  rw [hrange, Finset.sum_range_succ, Finset.sum_range_succ', show q + 1 = p from hq.symm]
  have hmid : ∑ j ∈ range q,
      (-1 : ZMod p) ^ (p - (j + 1)) * (p.choose (j + 1) : ZMod p) * g (m + (j + 1)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hjlt : j < q := Finset.mem_range.mp hj
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr
        (hp.dvd_choose_self (Nat.succ_ne_zero j) (by omega))]; simp
  simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero,
    Nat.choose_zero_right, add_zero, hmid, zero_add, neg_one_pow_prime_zmod hp]; ring

private lemma neg_one_pow_mul_choose_pred_prime {p j : ℕ} [Fact p.Prime] (hj : j < p) :
    (-1 : ZMod p) ^ (p - 1 - j) * (Nat.choose (p - 1) j : ZMod p) = 1 := by
  have hp : p.Prime := Fact.out
  induction j with
  | zero => simp [neg_one_pow_pred_prime_zmod hp]
  | succ j ih =>
    have ih' := ih (by omega)
    have hid := congrArg (fun x : ℕ ↦ (x : ZMod p)) (Nat.choose_succ_right_eq (p - 1) j)
    rw [Nat.cast_mul, Nat.cast_mul] at hid
    have hsum_nat : (p - 1 - j) + (j + 1) = p := by omega
    have hsub_cast : ((p - 1 - j : ℕ) : ZMod p) = -((j + 1 : ℕ) : ZMod p) :=
      eq_neg_of_add_eq_zero_left <| by
        simpa [Nat.cast_add, ZMod.natCast_self] using
          congrArg (fun x : ℕ ↦ (x : ZMod p)) hsum_nat
    rw [hsub_cast] at hid
    have hj_ne : ((j + 1 : ℕ) : ZMod p) ≠ 0 :=
      (ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) hj)
    have hchoose_eq : (Nat.choose (p - 1) (j + 1) : ZMod p) = -(Nat.choose (p - 1) j : ZMod p) :=
      mul_right_cancel₀ hj_ne (hid.trans (by ring))
    have hexp : p - 1 - j = (p - 1 - (j + 1)) + 1 := by omega
    rw [hexp, pow_succ] at ih'
    exact (by rw [hchoose_eq]; ring : _ =
      (-1 : ZMod p) ^ (p - 1 - (j + 1)) * (-1) * (Nat.choose (p - 1) j : ZMod p)).trans ih'

private lemma fwdDiff_iter_pred_prime_zmod {p : ℕ} [Fact p.Prime] (g : ℕ → ZMod p) (m : ℕ) :
    (fwdDiff^[p - 1]) g m = ∑ j ∈ range p, g (m + j) := by
  have hp : p.Prime := Fact.out
  rw [fwdDiff_iter_eq_sum, Nat.sub_add_cancel hp.pos]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [neg_one_pow_mul_choose_pred_prime (Finset.mem_range.mp hj), one_mul]

private def polyPart {L : ℕ} (p : ℕ) (Z : Fin L → ZMod p)
    (Y : Fin (p - 2) → Fin L → ZMod p) (r : Fin L) (m : ℕ) : ZMod p :=
  Z r + ∑ i : Fin (p - 2), (Nat.choose m (i.val + 1) : ZMod p) * Y i r

private lemma fwdDiff_iter_polyPart_eq_zero {p L : ℕ} (hp : p.Prime)
    (Z : Fin L → ZMod p) (Y : Fin (p - 2) → Fin L → ZMod p) (r : Fin L) :
    (fwdDiff^[p - 1]) (polyPart p Z Y r) = fun _ ↦ 0 := by
  unfold polyPart
  rw [fwdDiff_iter_add, fwdDiff_iter_const_of_pos (Nat.sub_pos_of_lt hp.one_lt), fwdDiff_iter_sum]
  ext m; simp only [zero_add]
  exact Finset.sum_eq_zero fun i _ ↦ by
    simpa [mul_comm] using
      congr_fun (fwdDiff_iter_choose_eq_zero (R := ZMod p) (Y i r) (by omega)) m

private lemma polyPart_mod_eq {p L : ℕ} (hp : p.Prime)
    (Z : Fin L → ZMod p) (Y : Fin (p - 2) → Fin L → ZMod p) (r : Fin L) (m : ℕ) :
    polyPart p Z Y r (m % p) = polyPart p Z Y r m := by
  have hper : ∀ t : ℕ, polyPart p Z Y r (t + p) = polyPart p Z Y r t := fun t ↦ by
    have hiter : (fwdDiff^[p]) (polyPart p Z Y r) = (fwdDiff^[(p - 1) + 1]) (polyPart p Z Y r) :=
      congrArg (fun k ↦ fwdDiff^[k] (polyPart p Z Y r)) (Nat.sub_add_cancel hp.pos).symm
    have hdiff : (fwdDiff^[p]) (polyPart p Z Y r) t = 0 := by
      rw [hiter, Function.iterate_succ_apply', fwdDiff_iter_polyPart_eq_zero hp]; simp [fwdDiff]
    rw [fwdDiff_iter_prime_zmod hp] at hdiff; exact sub_eq_zero.mp hdiff
  have hmul : ∀ q : ℕ, polyPart p Z Y r (m % p + p * q) = polyPart p Z Y r (m % p) := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, hper, ih]
  conv_rhs => rw [← Nat.mod_add_div m p]
  exact (hmul (m / p)).symm

private def remPart {L : ℕ} (p : ℕ) (X : Fin L → ZMod p) (r : Fin L) (m : ℕ) : ZMod p :=
  ((m / p : ℕ) : ZMod p) + if m % p = p - 1 then X r else 0

private lemma remPart_periodic_sq {p L : ℕ} (X : Fin L → ZMod p) (r : Fin L) (m : ℕ) :
    remPart p X r (m + p * p) = remPart p X r m := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [remPart]
  · unfold remPart; rw [Nat.add_mul_div_left m p hp, Nat.add_mul_mod_self_left m p p]
    simp [Nat.cast_add]

private lemma fwdDiff_iter_remPart {p L : ℕ} [Fact p.Prime]
    (X : Fin L → ZMod p) (r : Fin L) (m : ℕ) :
    (fwdDiff^[p - 1]) (remPart p X r) m = X r + ((m % p : ℕ) : ZMod p) := by
  have hp : p.Prime := Fact.out
  rw [fwdDiff_iter_pred_prime_zmod]; unfold remPart; rw [Finset.sum_add_distrib]
  let a := m / p
  let k := m % p
  have hk_lt : k < p := Nat.mod_lt m hp.pos
  have hm_eq : m = k + a * p := by
    dsimp [a, k]; have := Nat.div_add_mod m p; linarith [mul_comm p (m / p)]
  have hsum1 : ∑ j ∈ range p, (((m + j) / p : ℕ) : ZMod p) = (k : ZMod p) := by
    have hsplit_p : p = (p - k) + k := (Nat.sub_add_cancel hk_lt.le).symm
    rw [congrArg range hsplit_p, Finset.sum_range_add]
    have h1 : ∑ j ∈ range (p - k), (((m + j) / p : ℕ) : ZMod p) =
        ((p - k : ℕ) : ZMod p) * (a : ZMod p) := by
      have hconst : ∀ j ∈ range (p - k), (((m + j) / p : ℕ) : ZMod p) = (a : ZMod p) := by
        intro j hj
        have hjlt : j < p - k := Finset.mem_range.mp hj
        rw [show m + j = (k + j) + a * p by omega, Nat.add_mul_div_right _ _ hp.pos,
          Nat.div_eq_of_lt (by omega), zero_add]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : ∑ i ∈ range k, (((m + (p - k + i)) / p : ℕ) : ZMod p) =
        (k : ZMod p) * ((a : ZMod p) + 1) := by
      have hconst : ∀ i ∈ range k,
          (((m + (p - k + i)) / p : ℕ) : ZMod p) = (a : ZMod p) + 1 := by
        intro i hi
        have hilt : i < k := Finset.mem_range.mp hi
        have hmi : m + (p - k + i) = i + (a + 1) * p := by
          calc m + (p - k + i) = k + a * p + (p - k + i) := by rw [hm_eq]
            _ = i + (k + (p - k)) + a * p := by ring
            _ = i + p + a * p := by rw [Nat.add_sub_of_le hk_lt.le]
            _ = i + (a + 1) * p := by ring
        rw [hmi, Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_of_lt (lt_trans hilt hk_lt),
          zero_add, Nat.cast_add, Nat.cast_one]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [h1, h2]
    have hpk_zero : ((p - k : ℕ) : ZMod p) + (k : ZMod p) = 0 := by
      simpa [Nat.cast_add, ZMod.natCast_self] using
        congrArg (fun x : ℕ ↦ (x : ZMod p)) hsplit_p.symm
    calc ((p - k : ℕ) : ZMod p) * (a : ZMod p) + (k : ZMod p) * ((a : ZMod p) + 1)
        = (((p - k : ℕ) : ZMod p) + (k : ZMod p)) * (a : ZMod p) + (k : ZMod p) := by ring
      _ = (k : ZMod p) := by rw [hpk_zero, zero_mul, zero_add]
  have hsum2 : ∑ j ∈ range p, (if (m + j) % p = p - 1 then X r else 0) = X r := by
    let j₀ := p - 1 - k
    have hj₀_mem : j₀ ∈ range p := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single j₀]
    · have hmj₀ : m + j₀ = (p - 1) + a * p := by dsimp [j₀]; omega
      rw [hmj₀, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (Nat.sub_lt hp.pos Nat.one_pos)]; simp
    · intro j hj hne
      have hj_lt : j < p := Finset.mem_range.mp hj
      have hmod_ne : (m + j) % p ≠ p - 1 := fun heq ↦ by
        have hmj : (m + j) % p = (k + j) % p := by
          rw [hm_eq, Nat.add_assoc, Nat.add_comm (a * p) j, ← Nat.add_assoc,
            Nat.add_mul_mod_self_right]
        rw [hmj] at heq
        have hj₀_lt : j₀ < p := by omega
        have hkj₀ : k + j₀ = p - 1 := by omega
        have hcast : ((k + j : ℕ) : ZMod p) = ((k + j₀ : ℕ) : ZMod p) := by
          rw [← ZMod.natCast_mod (k + j) p, heq, ← hkj₀]
        push_cast at hcast
        have hval := congrArg ZMod.val (add_left_cancel hcast)
        have : NeZero p := ⟨hp.ne_zero⟩
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hj_lt,
          Nat.mod_eq_of_lt hj₀_lt] at hval
        exact hne hval
      simp [hmod_ne]
    · intro hnot; exact False.elim (hnot hj₀_mem)
  rw [hsum1, hsum2, add_comm]

private def wordDiffL {p : ℕ} (N L : ℕ) (U : Fin N → ZMod p) : Fin N → ZMod p :=
  fun j ↦ wordShiftLeft N L U j - U j

private lemma wordDiffL_iter_wordShiftLeft {p N L : ℕ} (d k : ℕ) (U : Fin N → ZMod p) :
    (wordDiffL N L)^[d] (wordShiftLeft N k U) =
      wordShiftLeft N k ((wordDiffL N L)^[d] U) := by
  induction d generalizing U with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1; ext j; dsimp [wordDiffL]
    have hcomm : wordShiftLeft N L (wordShiftLeft N k U) j =
        wordShiftLeft N k (wordShiftLeft N L U) j := by
      rw [← wordShiftLeft_add, ← wordShiftLeft_add, Nat.add_comm]
    rw [hcomm]; rfl

private lemma wordDiffL_iter_periodic_block {p L : ℕ} (hp : p.Prime) (hL : 0 < L)
    (F : ℕ → Fin L → ZMod p) (hper : ∀ m r, F (m + p * p) r = F m r)
    (d : ℕ) (j : Fin (p * (p * L))) :
    ((wordDiffL (p * (p * L)) L)^[d]
      (fun i : Fin (p * (p * L)) ↦ F (i.val / L) ⟨i.val % L, Nat.mod_lt _ hL⟩)) j =
      ((fwdDiff^[d]) (fun m ↦ F m ⟨j.val % L, Nat.mod_lt _ hL⟩)) (j.val / L) := by
  have hpp : 0 < p * p := Nat.mul_pos hp.pos hp.pos
  have hN : 0 < p * (p * L) := Nat.mul_pos hp.pos (Nat.mul_pos hp.pos hL)
  have hper_mod : ∀ G : ℕ → Fin L → ZMod p,
      (∀ m r, G (m + p * p) r = G m r) → ∀ m r, G (m % (p * p)) r = G m r := fun G hG m r ↦ by
    have hmul : ∀ q : ℕ, G (m % (p * p) + (p * p) * q) r = G (m % (p * p)) r := fun q ↦ by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, hG, ih]
    conv_rhs => rw [← Nat.div_add_mod m (p * p)]
    rw [Nat.add_comm ((p * p) * (m / (p * p))), hmul]
  induction d generalizing F j with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    let F' : ℕ → Fin L → ZMod p := fun m r ↦ fwdDiff (fun t ↦ F t r) m
    have hstep_per : ∀ m r, F' (m + p * p) r = F' m r := fun m r ↦ by
      dsimp [F', fwdDiff]; rw [Nat.add_right_comm m (p * p) 1, hper, hper]
    have hstep_fn : wordDiffL (p * (p * L)) L
        (fun i : Fin (p * (p * L)) ↦ F (i.val / L) ⟨i.val % L, Nat.mod_lt _ hL⟩) =
        fun i : Fin (p * (p * L)) ↦ F' (i.val / L) ⟨i.val % L, Nat.mod_lt _ hL⟩ := by
      ext i; dsimp [F', wordDiffL, fwdDiff]; rw [wordShiftLeft_apply_val hN]
      obtain ⟨hmod, hdiv⟩ := add_block_mod_div (x := i.val) hpp hL
      rw [mul_assoc p p L] at hmod hdiv
      have hfin : (⟨((i.val + L) % (p * (p * L))) % L, Nat.mod_lt _ hL⟩ : Fin L) =
          ⟨i.val % L, Nat.mod_lt _ hL⟩ := Fin.ext hmod
      simp only [hfin, hdiv, hper_mod F hper]
    rw [hstep_fn]; exact ih F' hstep_per j

private lemma sdsPolyDiffLift_eq_fullSeq {p L : ℕ} (hp : p.Prime) (hL : 0 < L)
    (Z : Fin L → ZMod p) (Y : Fin (p - 2) → Fin L → ZMod p) (X : Fin L → ZMod p)
    (j : Fin (p * (p * L))) :
    sdsPolyDiffLift p L Z Y X j =
      polyPart p Z Y ⟨j.val % L, Nat.mod_lt _ hL⟩ (j.val / L) +
        remPart p X ⟨j.val % L, Nat.mod_lt _ hL⟩ (j.val / L) := by
  rw [sdsPolyDiffLift_apply, sdsExtend_apply_of_pos (Nat.mul_pos hp.pos hL),
    polyDiffLift_apply_unfiltered hL]
  have hdiv_pL : j.val / (p * L) = (j.val / L) / p :=
    (congrArg (j.val / ·) (mul_comm p L)).trans (Nat.div_div_eq_div_mul j.val L p).symm
  have hfin : (⟨(j.val % (p * L)) % L, Nat.mod_lt _ hL⟩ : Fin L) = ⟨j.val % L, Nat.mod_lt _ hL⟩ :=
    Fin.ext (Nat.mod_mod_of_dvd j.val (dvd_mul_left L p))
  simp only [hfin, mod_mul_div_eq_div_mod hp.pos hL j.val, hdiv_pL]
  have hpoly := polyPart_mod_eq hp Z Y ⟨j.val % L, Nat.mod_lt _ hL⟩ (j.val / L)
  unfold polyPart at hpoly ⊢; unfold remPart; rw [hpoly]; ring

private lemma wordDiffL_iter_sdsPolyDiffLift {p L : ℕ} [Fact p.Prime] (hL : 0 < L)
    (Z : Fin L → ZMod p) (Y : Fin (p - 2) → Fin L → ZMod p) (X : Fin L → ZMod p)
    (j : Fin (p * (p * L))) :
    ((wordDiffL (p * (p * L)) L)^[p - 1] (sdsPolyDiffLift p L Z Y X)) j =
      sdsExtend p X ⟨j.val % (p * L), Nat.mod_lt _ (Nat.mul_pos (Fact.out : p.Prime).pos hL)⟩ := by
  have hp : p.Prime := Fact.out
  let F : ℕ → Fin L → ZMod p := fun m r ↦ polyPart p Z Y r m + remPart p X r m
  have hF_per : ∀ m r, F (m + p * p) r = F m r := fun m r ↦ by
    dsimp [F]; rw [← polyPart_mod_eq hp Z Y r (m + p * p), Nat.add_mul_mod_self_left,
      polyPart_mod_eq hp Z Y r m, remPart_periodic_sq]
  rw [funext (sdsPolyDiffLift_eq_fullSeq hp hL Z Y X),
    wordDiffL_iter_periodic_block hp hL F hF_per (p - 1) j]
  dsimp only [F]; rw [fwdDiff_iter_add, fwdDiff_iter_polyPart_eq_zero hp]; dsimp only
  rw [zero_add, fwdDiff_iter_remPart, sdsExtend_apply_of_pos hL]
  have hfin : (⟨(j.val % (p * L)) % L, Nat.mod_lt _ hL⟩ : Fin L) = ⟨j.val % L, Nat.mod_lt _ hL⟩ :=
    Fin.ext (Nat.mod_mod_of_dvd j.val (dvd_mul_left L p))
  simp only [hfin, mod_mul_div_eq_div_mod hp.pos hL j.val]

private lemma wordShiftLeft_sdsExtend_of_sdsPolyDiffLift {p L k : ℕ} [Fact p.Prime] (hL : 0 < L)
    {Z₁ Z₂ : Fin L → ZMod p} {Y₁ Y₂ : Fin (p - 2) → Fin L → ZMod p} {X₁ X₂ : Fin L → ZMod p}
    (hk : wordShiftLeft (p * (p * L)) k (sdsPolyDiffLift p L Z₁ Y₁ X₁) =
      sdsPolyDiffLift p L Z₂ Y₂ X₂) :
    wordShiftLeft (p * L) k (sdsExtend p X₁) = sdsExtend p X₂ := by
  have hp : p.Prime := Fact.out
  have hpL : 0 < p * L := Nat.mul_pos hp.pos hL
  have hdiff := congrArg ((wordDiffL (p * (p * L)) L)^[p - 1]) hk
  rw [wordDiffL_iter_wordShiftLeft] at hdiff; ext i
  have hj := congr_fun hdiff ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_mul_of_pos_left _ hp.pos)⟩
  rw [wordShiftLeft_apply_val (Nat.mul_pos hp.pos hpL), wordDiffL_iter_sdsPolyDiffLift hL,
    wordDiffL_iter_sdsPolyDiffLift hL] at hj
  rw [wordShiftLeft_apply_val hpL]
  have hfin1 : (⟨((i.val + k) % (p * (p * L))) % (p * L), Nat.mod_lt _ hpL⟩ : Fin (p * L)) =
      ⟨(i.val + k) % (p * L), Nat.mod_lt _ hpL⟩ :=
    Fin.ext (Nat.mod_mod_of_dvd _ (dvd_mul_left (p * L) p))
  have hfin2 : (⟨i.val % (p * L), Nat.mod_lt _ hpL⟩ : Fin (p * L)) = i :=
    Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simpa only [Fin.val_mk, hfin1, hfin2] using hj

/-- Over a prime field `ZMod p` (`1 ≤ n`), `sdsPolyDiffLift p (p ^ (n - 1)) Z Y X` has minimal
cyclic period `p * (p * p ^ (n - 1)) = p ^ (n + 1)`. -/
theorem hasMinimalPeriod_sdsPolyDiffLift (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n)
    (Z : Fin (p ^ (n - 1)) → ZMod p) (Y : Fin (p - 2) → Fin (p ^ (n - 1)) → ZMod p)
    (X : Fin (p ^ (n - 1)) → ZMod p) :
    ∀ d : ℕ, 0 < d → d < p * (p * p ^ (n - 1)) →
      wordRotate (p * (p * p ^ (n - 1))) d (sdsPolyDiffLift p (p ^ (n - 1)) Z Y X) ≠
        sdsPolyDiffLift p (p ^ (n - 1)) Z Y X := by
  have hp : p.Prime := Fact.out
  have hpow : p * (p * p ^ (n - 1)) = p ^ (n + 1) := by
    rw [show p * p ^ (n - 1) = p ^ n by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn],
      mul_comm, ← pow_succ]
  rw [sdsPolyDiffLift_def]
  exact hasMinimalPeriod_sdsExtend_of_mul_eq_pow (by omega)
    (Nat.mul_pos hp.pos (pow_pos hp.pos _)) hpow _

/-- If two lifted sequences `sdsPolyDiffLift p L Z₁ Y₁ X₁` and `sdsPolyDiffLift p L Z₂ Y₂ X₂`
(`0 < L`, `p` prime) define the same necklace, then the seed extensions `sdsExtend p X₁` and
`sdsExtend p X₂` also define the same necklace. -/
theorem necklace_sdsExtend_eq_of_sdsPolyDiffLift (p : ℕ) [Fact p.Prime] {L : ℕ} (hL : 0 < L)
    {Z₁ Z₂ : Fin L → ZMod p} {Y₁ Y₂ : Fin (p - 2) → Fin L → ZMod p} {X₁ X₂ : Fin L → ZMod p}
    (h : Necklace.mk (sdsPolyDiffLift p L Z₁ Y₁ X₁) =
      Necklace.mk (sdsPolyDiffLift p L Z₂ Y₂ X₂)) :
    Necklace.mk (sdsExtend p X₁) = Necklace.mk (sdsExtend p X₂) := by
  rw [necklace_mk_eq_mk_iff_wordShiftLeft] at h ⊢
  rcases h with ⟨k, hk⟩; exact ⟨k, wordShiftLeft_sdsExtend_of_sdsPolyDiffLift hL hk⟩

private lemma polyDiffLift_inj_Z_Y {p L : ℕ} (hp : p.Prime)
    {Z₁ Z₂ : Fin L → ZMod p} {Y₁ Y₂ : Fin (p - 2) → Fin L → ZMod p} {X : Fin L → ZMod p}
    (h : polyDiffLift p L Z₁ Y₁ X = polyDiffLift p L Z₂ Y₂ X) : Z₁ = Z₂ ∧ Y₁ = Y₂ := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨by ext r; exact Fin.elim0 r, by ext i r; exact Fin.elim0 r⟩
  have hZ : Z₁ = Z₂ := by
    ext r
    have hj := congr_fun h ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_mul_of_pos_left L hp.pos)⟩
    rw [polyDiffLift_apply_unfiltered hL, polyDiffLift_apply_unfiltered hL] at hj
    have hp1_ne : (0 : ℕ) ≠ p - 1 := by have := hp.two_le; omega
    have hsum0 : ∀ Y : Fin (p - 2) → Fin L → ZMod p,
        ∑ i : Fin (p - 2), (Nat.choose 0 (i.val + 1) : ZMod p) * Y i r = 0 := fun Y ↦
      Finset.sum_eq_zero fun i _ ↦ by simp [Nat.choose_eq_zero_of_lt (Nat.succ_pos i.val)]
    have hfin : (⟨r.val % L, Nat.mod_lt _ hL⟩ : Fin L) = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
    simpa only [Fin.val_mk, Nat.div_eq_of_lt r.isLt, hfin, hsum0, hp1_ne, ↓reduceIte,
      add_zero] using hj
  subst hZ; refine ⟨rfl, ?_⟩
  have hY_nat : ∀ s : ℕ, (hs : s < p - 2) → Y₁ ⟨s, hs⟩ = Y₂ ⟨s, hs⟩ := fun s ↦ by
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro hs; ext r; let k := s + 1
      have hj_lt : k * L + r.val < p * L := by
        have := Nat.mul_le_mul_right L (show k < p by omega); nlinarith [r.isLt]
      have hj := congr_fun h ⟨k * L + r.val, hj_lt⟩
      rw [polyDiffLift_apply_unfiltered hL, polyDiffLift_apply_unfiltered hL] at hj
      have hdiv : (k * L + r.val) / L = k := by
        rw [mul_comm k L, Nat.mul_add_div hL, Nat.div_eq_of_lt r.isLt, add_zero]
      have hfin : (⟨(k * L + r.val) % L, Nat.mod_lt _ hL⟩ : Fin L) = r :=
        Fin.ext (by
          dsimp only; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt])
      simp only [hdiv, hfin, show k ≠ p - 1 by omega, ↓reduceIte, add_zero] at hj
      have hsum_eq := add_left_cancel hj
      let i₀ : Fin (p - 2) := ⟨s, hs⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hsum_eq
      have herase : ∑ i ∈ univ.erase i₀, (Nat.choose k (i.val + 1) : ZMod p) * Y₁ i r =
          ∑ i ∈ univ.erase i₀, (Nat.choose k (i.val + 1) : ZMod p) * Y₂ i r :=
        Finset.sum_congr rfl fun i hi ↦ by
          rcases lt_or_gt_of_ne (fun he : i.val = s ↦ (Finset.mem_erase.mp hi).1 (Fin.ext he)) with
            hlt | hgt
          · rw [ih i.val hlt i.isLt]
          · simp [Nat.choose_eq_zero_of_lt (show k < i.val + 1 by dsimp [k]; omega)]
      rw [herase] at hsum_eq
      simpa [show Nat.choose k (i₀.val + 1) = 1 from Nat.choose_self k] using
        add_right_cancel hsum_eq
  ext i r; exact congr_fun (hY_nat i.val i.isLt) r

/-- For a fixed seed word `X : Fin (p ^ (n - 1)) → ZMod p` (`1 ≤ n`, `p` prime) and zero-initial
words `Z₁, Z₂` (`Z₁ 0 = 0`, `Z₂ 0 = 0`), equality of the necklaces
`Necklace.mk (sdsPolyDiffLift p (p ^ (n - 1)) Z₁ Y₁ X)` and
`Necklace.mk (sdsPolyDiffLift p (p ^ (n - 1)) Z₂ Y₂ X)` forces `Z₁ = Z₂` and `Y₁ = Y₂`. -/
theorem sdsPolyDiffLift_inj_of_eq_rep (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n)
    {Z₁ Z₂ : Fin (p ^ (n - 1)) → ZMod p}
    (hZ₁ : Z₁ ⟨0, pow_pos (Fact.out : p.Prime).pos _⟩ = 0)
    (hZ₂ : Z₂ ⟨0, pow_pos (Fact.out : p.Prime).pos _⟩ = 0)
    {Y₁ Y₂ : Fin (p - 2) → Fin (p ^ (n - 1)) → ZMod p} {X : Fin (p ^ (n - 1)) → ZMod p}
    (h : Necklace.mk (sdsPolyDiffLift p (p ^ (n - 1)) Z₁ Y₁ X) =
      Necklace.mk (sdsPolyDiffLift p (p ^ (n - 1)) Z₂ Y₂ X)) : Z₁ = Z₂ ∧ Y₁ = Y₂ := by
  have hp : p.Prime := Fact.out
  let L := p ^ (n - 1)
  have hL : 0 < L := pow_pos hp.pos _
  have hpL : 0 < p * L := Nat.mul_pos hp.pos hL
  have hN : 0 < p * (p * L) := Nat.mul_pos hp.pos hpL
  rcases necklace_mk_eq_mk_iff_wordShiftLeft.mp h with ⟨k₀, hk₀⟩
  let k := k₀ % (p * (p * L))
  have hk : wordShiftLeft (p * (p * L)) k (sdsPolyDiffLift p L Z₁ Y₁ X) =
      sdsPolyDiffLift p L Z₂ Y₂ X := by dsimp [k]; rwa [wordShiftLeft_mod]
  have hfixX := wordShiftLeft_sdsExtend_of_sdsPolyDiffLift hL hk
  have hk_mod_zero : k % (p * L) = 0 := by
    by_contra hne
    exact hasMinimalPeriod_sdsExtend_prime_pow p hn X (k % (p * L)) (Nat.pos_of_ne_zero hne)
      (Nat.mod_lt _ hpL)
      (wordRotate_eq_self_iff_wordShiftLeft.mpr ((wordShiftLeft_mod _ _ _).trans hfixX))
  rcases Nat.dvd_of_mod_eq_zero hk_mod_zero with ⟨q, hkq⟩
  have hkq' : k = q * (p * L) := by linarith
  have hq_lt : q < p := by
    have hk_lt : k < p * (p * L) := Nat.mod_lt _ hN
    by_contra hge; have := Nat.mul_le_mul_right (p * L) (show p ≤ q by omega); omega
  rw [hkq', sdsPolyDiffLift_def, sdsPolyDiffLift_def,
    wordShiftLeft_mul_sdsExtend hp.pos hpL] at hk
  have hzero_eval : ∀ (Z : Fin L → ZMod p) (Y : Fin (p - 2) → Fin L → ZMod p),
      Z ⟨0, hL⟩ = 0 → sdsExtend p (polyDiffLift p L Z Y X) ⟨0, hN⟩ = 0 := fun Z Y hZ0 ↦ by
    rw [sdsExtend_apply_of_pos hpL, polyDiffLift_apply_unfiltered hL]
    have hp1_ne : (0 : ℕ) ≠ p - 1 := by have := hp.two_le; omega
    have hsum0 : ∑ i : Fin (p - 2), (Nat.choose 0 (i.val + 1) : ZMod p) * Y i ⟨0, hL⟩ = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [Nat.choose_eq_zero_of_lt (Nat.succ_pos i.val)]
    simp only [Nat.zero_div, Nat.cast_zero, add_zero, Nat.zero_mod, hZ0, hsum0, hp1_ne,
      ↓reduceIte]
  have hq0_cast : (q : ZMod p) = 0 := by
    have h0 : sdsExtend p (polyDiffLift p L Z₁ Y₁ X) ⟨0, hN⟩ + (q : ZMod p) =
        sdsExtend p (polyDiffLift p L Z₂ Y₂ X) ⟨0, hN⟩ := congr_fun hk ⟨0, hN⟩
    rwa [hzero_eval Z₁ Y₁ hZ₁, hzero_eval Z₂ Y₂ hZ₂, zero_add] at h0
  have hq0 : q = 0 := by
    by_contra hq_ne
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hq_ne) hq_lt
      ((ZMod.natCast_eq_zero_iff q p).mp hq0_cast)
  subst hq0; simp only [Nat.cast_zero, add_zero] at hk
  exact polyDiffLift_inj_Z_Y hp (sdsExtend_injective hp.pos hk)

private lemma card_zeroInitWords {p L : ℕ} [Fact p.Prime] (hL : 0 < L) :
    Fintype.card {Z : Fin L → ZMod p // Z ⟨0, hL⟩ = 0} = p ^ (L - 1) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  let e : {Z : Fin (m + 1) → ZMod p // Z ⟨0, hL⟩ = 0} ≃ (Fin m → ZMod p) :=
    { toFun := fun Z i ↦ Z.val i.succ, invFun := fun W ↦ ⟨Fin.cons 0 W, rfl⟩
      left_inv := fun Z ↦ Subtype.ext (by ext j; refine Fin.cases Z.property.symm (fun _ ↦ rfl) j)
      right_inv := fun W ↦ by ext i; rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_fin]; simp

/-- Given any section `σ` choosing one representative seed word `σ c : Fin (p ^ (n - 1)) → ZMod p`
for each canonical self-dual necklace `c` of period `p ^ n` (`1 ≤ n`, `p` prime), the
polynomial-difference lifting map
`(Z, Y, c) ↦ Necklace.mk (sdsPolyDiffLift p (p ^ (n - 1)) Z Y (σ c))` is a bijection from
zero-initial words `Z` (`Z 0 = 0`), intermediate tuples `Y`, and canonical self-dual necklaces `c`
of period `p ^ n` onto all canonical self-dual necklaces of period `p ^ (n + 1)`. -/
theorem bijective_sdsPolyDiffLift_of_section (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n)
    (σ : Set.range (fun X : Fin (p ^ (n - 1)) → ZMod p ↦ Necklace.mk (sdsExtend p X)) →
      (Fin (p ^ (n - 1)) → ZMod p))
    (hσ : ∀ c, Necklace.mk (sdsExtend p (σ c)) = c.val) :
    Function.Bijective
      (fun t : {Z : Fin (p ^ (n - 1)) → ZMod p //
          Z ⟨0, pow_pos (Fact.out : p.Prime).pos _⟩ = 0} ×
          (Fin (p - 2) → Fin (p ^ (n - 1)) → ZMod p) ×
          Set.range (fun X : Fin (p ^ (n - 1)) → ZMod p ↦ Necklace.mk (sdsExtend p X)) ↦
        (⟨Necklace.mk (sdsPolyDiffLift p (p ^ (n - 1)) t.1.val t.2.1 (σ t.2.2)),
          ⟨polyDiffLift p (p ^ (n - 1)) t.1.val t.2.1 (σ t.2.2),
            (congrArg Necklace.mk (sdsPolyDiffLift_def p _ _ _ _)).symm⟩⟩ :
          Set.range (fun W : Fin (p * p ^ (n - 1)) → ZMod p ↦ Necklace.mk (sdsExtend p W)))) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let L := p ^ (n - 1)
  have hL : 0 < L := pow_pos hp.pos _
  rw [Fintype.bijective_iff_injective_and_card]; refine ⟨?_, ?_⟩
  · intro t₁ t₂ heq
    have hneck : Necklace.mk (sdsPolyDiffLift p L t₁.1.val t₁.2.1 (σ t₁.2.2)) =
        Necklace.mk (sdsPolyDiffLift p L t₂.1.val t₂.2.1 (σ t₂.2.2)) := congrArg Subtype.val heq
    have hX := necklace_sdsExtend_eq_of_sdsPolyDiffLift p hL hneck
    rw [hσ t₁.2.2, hσ t₂.2.2] at hX
    have hc : t₁.2.2 = t₂.2.2 := Subtype.ext hX
    rcases t₁ with ⟨Z₁, Y₁, c₁⟩; rcases t₂ with ⟨Z₂, Y₂, c₂⟩
    dsimp only at hc hneck; subst hc
    obtain ⟨hZ, hY⟩ := sdsPolyDiffLift_inj_of_eq_rep p hn Z₁.property Z₂.property hneck
    exact Prod.ext (Subtype.ext hZ) (Prod.ext hY rfl)
  · rw [Fintype.card_prod, Fintype.card_prod, card_zeroInitWords hL, Fintype.card_fun,
      Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin,
      card_canonicalSDSNecklaces_prime_pow p hn]
    have hpow : p * L = p ^ ((n + 1) - 1) := by
      dsimp [L]; rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn]
    let eRange : Set.range (fun W : Fin (p * L) → ZMod p ↦ Necklace.mk (sdsExtend p W)) ≃
        Set.range (fun W : Fin (p ^ ((n + 1) - 1)) → ZMod p ↦ Necklace.mk (sdsExtend p W)) :=
      Equiv.cast (by rw [hpow])
    rw [Fintype.card_congr eRange, card_canonicalSDSNecklaces_prime_pow p (n := n + 1) (by omega)]
    have hle : n ≤ L := le_pow_pred_of_two_le hp.two_le hn
    have hmul : L * (p - 2) = p * L - 2 * L := by
      rw [Nat.mul_sub_left_distrib, mul_comm L p, mul_comm L 2]
    have h2L : 2 * L ≤ p * L := Nat.mul_le_mul_right L hp.two_le
    rw [← pow_mul, ← pow_add, ← pow_add]; congr 1
    change (L - 1) + (L * (p - 2) + (L - n)) = p ^ ((n + 1) - 1) - (n + 1)
    rw [hpow.symm]; omega

/-- Recursive polynomial-difference lifting theorem over `ZMod p` (`p` prime, `1 ≤ n`):
(1) for every zero-initial word `Z`, intermediate words `Y`, and seed word `X` of length
`p ^ (n - 1)`, `sdsPolyDiffLift p (p ^ (n - 1)) Z Y X` is a self-dual sequence of minimal cyclic
period `p * (p * p ^ (n - 1)) = p ^ (n + 1)`;
(2) necklace equivalence of two lifts implies necklace equivalence of their seed extensions
`sdsExtend p X₁` and `sdsExtend p X₂`, and for the same seed representative `X₁ = X₂` forces
`Z₁ = Z₂` and `Y₁ = Y₂`;
(3) every canonical self-dual necklace `Necklace.mk (sdsExtend p W)` of period `p ^ (n + 1)` is
realized by some `(Z, Y, X)` with `Z 0 = 0`. -/
theorem isSelfDualSequence_polyDiffLift (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    (∀ (Z : Fin (p ^ (n - 1)) → ZMod p) (Y : Fin (p - 2) → Fin (p ^ (n - 1)) → ZMod p)
        (X : Fin (p ^ (n - 1)) → ZMod p),
      IsSelfDualSequence p (sdsPolyDiffLift p (p ^ (n - 1)) Z Y X) ∧
        ∀ d : ℕ, 0 < d → d < p * (p * p ^ (n - 1)) →
          wordRotate (p * (p * p ^ (n - 1))) d (sdsPolyDiffLift p (p ^ (n - 1)) Z Y X) ≠
            sdsPolyDiffLift p (p ^ (n - 1)) Z Y X) ∧
    (∀ {Z₁ Z₂ : Fin (p ^ (n - 1)) → ZMod p} {Y₁ Y₂ : Fin (p - 2) → Fin (p ^ (n - 1)) → ZMod p}
        {X₁ X₂ : Fin (p ^ (n - 1)) → ZMod p},
      Z₁ ⟨0, pow_pos (Fact.out : p.Prime).pos _⟩ = 0 →
      Z₂ ⟨0, pow_pos (Fact.out : p.Prime).pos _⟩ = 0 →
      Necklace.mk (sdsPolyDiffLift p (p ^ (n - 1)) Z₁ Y₁ X₁) =
        Necklace.mk (sdsPolyDiffLift p (p ^ (n - 1)) Z₂ Y₂ X₂) →
      Necklace.mk (sdsExtend p X₁) = Necklace.mk (sdsExtend p X₂) ∧
        (X₁ = X₂ → Z₁ = Z₂ ∧ Y₁ = Y₂)) ∧
    (∀ W : Fin (p * p ^ (n - 1)) → ZMod p,
      ∃ (Z : Fin (p ^ (n - 1)) → ZMod p) (Y : Fin (p - 2) → Fin (p ^ (n - 1)) → ZMod p)
        (X : Fin (p ^ (n - 1)) → ZMod p),
        Z ⟨0, pow_pos (Fact.out : p.Prime).pos _⟩ = 0 ∧
          Necklace.mk (sdsPolyDiffLift p (p ^ (n - 1)) Z Y X) =
            Necklace.mk (sdsExtend p W)) := by
  have hp : p.Prime := Fact.out
  have hL : 0 < p ^ (n - 1) := pow_pos hp.pos _
  refine ⟨fun Z Y X ↦ ⟨isSelfDualSequence_sdsPolyDiffLift p _ Z Y X,
      hasMinimalPeriod_sdsPolyDiffLift p hn Z Y X⟩,
    fun hZ₁ hZ₂ hneck ↦ ⟨necklace_sdsExtend_eq_of_sdsPolyDiffLift p hL hneck,
      fun hX ↦ by subst hX; exact sdsPolyDiffLift_inj_of_eq_rep p hn hZ₁ hZ₂ hneck⟩, fun W ↦ ?_⟩
  let σ : Set.range (fun X : Fin (p ^ (n - 1)) → ZMod p ↦ Necklace.mk (sdsExtend p X)) →
      (Fin (p ^ (n - 1)) → ZMod p) := fun c ↦ Classical.choose c.property
  have hσ : ∀ c, Necklace.mk (sdsExtend p (σ c)) = c.val := fun c ↦ Classical.choose_spec c.property
  obtain ⟨⟨Z, Y, c⟩, ht⟩ := (bijective_sdsPolyDiffLift_of_section p hn σ hσ).surjective
    ⟨Necklace.mk (sdsExtend p W), ⟨W, rfl⟩⟩
  exact ⟨Z.val, Y, σ c, Z.property, congrArg Subtype.val ht⟩

/-- Block evaluation of `polyDiffLift` at `p = 3`: the three length-`L` blocks of
`polyDiffLift 3 L Z (fun _ ↦ Y) X` are `Z`, `Z + Y`, and `Z + 2 * Y + X`. -/
theorem polyDiffLift_three_block {L : ℕ} (Z Y X : Fin L → ZMod 3) (r : Fin L) :
    polyDiffLift 3 L Z (fun _ ↦ Y) X ⟨r.val, by have := r.isLt; omega⟩ = Z r ∧
      polyDiffLift 3 L Z (fun _ ↦ Y) X ⟨L + r.val, by have := r.isLt; omega⟩ = Z r + Y r ∧
      polyDiffLift 3 L Z (fun _ ↦ Y) X ⟨2 * L + r.val, by have := r.isLt; omega⟩ =
        Z r + 2 * Y r + X r := by
  have hL : 0 < L := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 r)
  have hr : (⟨r.val % L, Nat.mod_lt _ hL⟩ : Fin L) = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
  refine ⟨?_, ?_, ?_⟩
  · rw [polyDiffLift_apply_unfiltered hL]; simp only [Nat.div_eq_of_lt r.isLt, hr]; simp
  · rw [polyDiffLift_apply_unfiltered hL]
    have hdiv : (L + r.val) / L = 1 := by
      rw [show L + r.val = r.val + L * 1 by ring, Nat.add_mul_div_left _ _ hL,
        Nat.div_eq_of_lt r.isLt, zero_add]
    have hfin : (⟨(L + r.val) % L, Nat.mod_lt _ hL⟩ : Fin L) = r :=
      Fin.ext (by dsimp only; rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt])
    simp only [hdiv, hfin]; simp
  · rw [polyDiffLift_apply_unfiltered hL]
    have hdiv : (2 * L + r.val) / L = 2 := by
      rw [mul_comm 2 L, Nat.mul_add_div hL, Nat.div_eq_of_lt r.isLt, add_zero]
    have hfin : (⟨(2 * L + r.val) % L, Nat.mod_lt _ hL⟩ : Fin L) = r :=
      Fin.ext (by dsimp only; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt
          r.isLt])
    simp only [hdiv, hfin]; simp

/-- Ternary (`p = 3`) specialization of `isSelfDualSequence_polyDiffLift` for `[V, V + 1, V + 2]`
with `V = (Z, Z + Y, Z + 2 Y + X)`. -/
theorem isSelfDualSequence_polyDiffLift_three {n : ℕ} (hn : 1 ≤ n) :
    (∀ (Z Y X : Fin (3 ^ (n - 1)) → ZMod 3),
      IsSelfDualSequence 3 (sdsPolyDiffLift 3 (3 ^ (n - 1)) Z (fun _ ↦ Y) X) ∧
        ∀ d : ℕ, 0 < d → d < 3 * (3 * 3 ^ (n - 1)) →
          wordRotate (3 * (3 * 3 ^ (n - 1))) d
              (sdsPolyDiffLift 3 (3 ^ (n - 1)) Z (fun _ ↦ Y) X) ≠
            sdsPolyDiffLift 3 (3 ^ (n - 1)) Z (fun _ ↦ Y) X) ∧
    (∀ {Z₁ Z₂ Y₁ Y₂ X₁ X₂ : Fin (3 ^ (n - 1)) → ZMod 3},
      Z₁ ⟨0, pow_pos (by decide) _⟩ = 0 →
      Z₂ ⟨0, pow_pos (by decide) _⟩ = 0 →
      Necklace.mk (sdsPolyDiffLift 3 (3 ^ (n - 1)) Z₁ (fun _ ↦ Y₁) X₁) =
        Necklace.mk (sdsPolyDiffLift 3 (3 ^ (n - 1)) Z₂ (fun _ ↦ Y₂) X₂) →
      Necklace.mk (sdsExtend 3 X₁) = Necklace.mk (sdsExtend 3 X₂) ∧
        (X₁ = X₂ → Z₁ = Z₂ ∧ Y₁ = Y₂)) ∧
    (∀ W : Fin (3 * 3 ^ (n - 1)) → ZMod 3,
      ∃ Z Y X : Fin (3 ^ (n - 1)) → ZMod 3,
        Z ⟨0, pow_pos (by decide) _⟩ = 0 ∧
          Necklace.mk (sdsPolyDiffLift 3 (3 ^ (n - 1)) Z (fun _ ↦ Y) X) =
            Necklace.mk (sdsExtend 3 W)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨h1, h2, h3⟩ := isSelfDualSequence_polyDiffLift 3 hn
  refine ⟨fun Z Y X ↦ h1 Z (fun _ ↦ Y) X,
    fun hZ₁ hZ₂ hneck ↦ ⟨(h2 hZ₁ hZ₂ hneck).1,
      fun heqX ↦ ⟨((h2 hZ₁ hZ₂ hneck).2 heqX).1, congr_fun ((h2 hZ₁ hZ₂ hneck).2 heqX).2 0⟩⟩,
    fun W ↦ ?_⟩
  obtain ⟨Z, Y, X, hZ0, hW⟩ := h3 W
  rw [show Y = fun _ ↦ Y 0 by ext i r; fin_cases i; rfl] at hW
  exact ⟨Z, Y 0, X, hZ0, hW⟩

/-- Sharpness witness at `(p, n) = (3, 1)`: if distinct representatives `X₁ ≠ X₂` of the same
canonical self-dual necklace are allowed, `sdsPolyDiffLift` can produce the same necklace with
`Z 0 = 0` and `Y₁ ≠ Y₂` (`(0, 0, 1, 1, 1, 2, 2, 2, 0)` vs its `1`-step shift
`(0, 1, 1, 1, 2, 2, 2, 0, 0)`). -/
theorem exists_sdsPolyDiffLift_eq_necklace_ne_Y_three_one :
    ∃ (Z : Fin 1 → ZMod 3) (Y₁ Y₂ : Fin 1 → Fin 1 → ZMod 3) (X₁ X₂ : Fin 1 → ZMod 3),
      Z 0 = 0 ∧ Y₁ ≠ Y₂ ∧
        Necklace.mk (sdsPolyDiffLift 3 1 Z Y₁ X₁) =
          Necklace.mk (sdsPolyDiffLift 3 1 Z Y₂ X₂) := by
  refine ⟨fun _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 1, fun _ ↦ 1, fun _ ↦ 2, rfl,
    fun h ↦ by have h0 := congr_fun (congr_fun h 0) 0; revert h0; decide, ?_⟩
  rw [necklace_mk_eq_mk_iff_wordShiftLeft]; exact ⟨1, by ext j; fin_cases j <;> decide⟩

end PolyDiffLift

section ConcreteBenchmarks

/-- At `(p, n) = (3, 1)` (length `3`), there is `3 ^ (3 ^ 0 - 1) = 1` canonical self-dual
necklace over `ZMod 3`. -/
theorem card_canonicalSDSNecklaces_three_one :
    Fintype.card (Set.range (fun X : Fin 1 → ZMod 3 ↦ Necklace.mk (sdsExtend 3 X))) = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  simpa using card_canonicalSDSNecklaces_prime_pow 3 (n := 1) le_rfl

/-- Every canonical self-dual sequence `sdsExtend 3 X` (`X : Fin 1 → ZMod 3`) of length `3` lies
in the cyclic necklace class of `![0, 1, 2]`. -/
theorem necklace_sdsExtend_three_one_eq (X : Fin 1 → ZMod 3) :
    Necklace.mk (sdsExtend 3 X) = Necklace.mk (![0, 1, 2] : Fin 3 → ZMod 3) := by
  rw [← show sdsExtend 3 (0 : Fin 1 → ZMod 3) = (![0, 1, 2] : Fin 3 → ZMod 3) by
    ext j; fin_cases j <;> decide]
  have hsub : Subsingleton (Set.range (fun Y : Fin 1 → ZMod 3 ↦ Necklace.mk (sdsExtend 3 Y))) :=
    Fintype.card_le_one_iff_subsingleton.mp (by rw [card_canonicalSDSNecklaces_three_one])
  exact congrArg Subtype.val (Subsingleton.elim
    (⟨Necklace.mk (sdsExtend 3 X), ⟨X, rfl⟩⟩ :
      Set.range (fun Y : Fin 1 → ZMod 3 ↦ Necklace.mk (sdsExtend 3 Y)))
    ⟨Necklace.mk (sdsExtend 3 0), ⟨0, rfl⟩⟩)

/-- At `(p, n) = (3, 2)` (length `9`), there are `3 ^ (3 ^ 1 - 2) = 3` canonical self-dual
necklaces over `ZMod 3`. -/
theorem card_canonicalSDSNecklaces_three_two :
    Fintype.card (Set.range (fun X : Fin 3 → ZMod 3 ↦ Necklace.mk (sdsExtend 3 X))) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  simpa using card_canonicalSDSNecklaces_prime_pow 3 (n := 2) (by decide)

end ConcreteBenchmarks

end InformationTheory.Coding
