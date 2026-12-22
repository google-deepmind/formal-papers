module

public import PaperLib.Analysis.SignRegularity.SignVariations
public import PaperLib.Analysis.TotalPositivity.SignNonReversal

import PaperLib.Analysis.SignRegularity.Density
import PaperLib.Analysis.SignRegularity.VariationDiminishing

/-!
# Whitney Density, Pinkus Duality, and Order-Bounded Variation Diminishing

Alternating vectors (`Matrix.IsAlternatingVec`, `Matrix.altVec`, `Matrix.altSign`), Pinkus's
sign-change duality (`Matrix.strongSignChanges_add_weakSignChanges_altSign`), order-bounded Whitney
density of totally positive matrices inside totally nonnegative matrices, strict and weak
variation-diminishing predicates (`Matrix.HasStrictVariationDiminishingAt`,
`Matrix.HasWeakVariationDiminishingAt`) built on canonical `SignVariations` invariants, sign-block
column aggregation (`Matrix.exists_mulVec_eq_isTotallyPositive_altVec`), order-bounded variation
diminution for `TP_r` and `TN_r`, order-bounded and full variation-diminishing characterizations
of `TP_k`, `TP`, `TN_k`, and `TN`, and concrete `Fin 2` / `Fin 3` witnesses.

## Main declarations

* Alternating vectors & Pinkus duality: `Matrix.IsAlternatingVec` (`_def`, `_iff`),
  `Matrix.altVec` (`_def`, `_apply`, `Matrix.isAlternatingVec_altVec`), `Matrix.altSign` (`_def`,
  `_apply`, `altSign_altSign`, `altSign_zero`, `altSign_eq_zero_iff`, `altSign_smul`),
  `Matrix.weakSignChanges_eq_sub_one_of_isAlternatingVec`,
  `Matrix.strongSignChanges_add_weakSignChanges_altSign`, `Matrix.strongSignChanges_single`,
  `Matrix.firstNonzeroSign_eq_sign_of_lt`, `Matrix.lastNonzeroSign_eq_sign_of_lt`,
  `Matrix.firstNonzeroSign_eq_sign_zero_of_ne_zero`,
  `Matrix.lastNonzeroSign_eq_sign_last_of_ne_zero`,
  `Matrix.firstNonzeroSign_eq_firstStrongSign_of_weakSignChanges_eq_strongSignChanges`,
  `Matrix.lastNonzeroSign_eq_lastStrongSign_of_weakSignChanges_eq_strongSignChanges`.
* Whitney's density theorem: `Matrix.exists_isTotallyPositiveOfOrder_abs_sub_lt`,
  `Matrix.exists_tendsto_isTotallyPositiveOfOrder`, `Matrix.isClosed_isTotallyNonnegOfOrder`,
  `Matrix.closure_isTotallyPositiveOfOrder`, `Matrix.dense_isTotallyPositiveOfOrder`,
  `Matrix.exists_isTotallyPositive_abs_sub_lt`, `Matrix.exists_tendsto_isTotallyPositive`.
* Variation-diminishing predicates: `Matrix.HasStrictVariationDiminishingAt`,
  `Matrix.HasWeakVariationDiminishingAt` (`_def`, `_iff`, `hasWeakVariationDiminishingAt_zero`,
  `.hasWeakVariationDiminishingAt`, `.smul_of_ne_zero`, `hasStrictVariationDiminishingAt_neg_iff`,
  `hasWeakVariationDiminishingAt_neg_iff`, `.submatrix`).
* Column aggregation & order-bounded variation diminishing:
  `Matrix.exists_mulVec_eq_isTotallyPositive_altVec`,
  `Matrix.IsTotallyPositiveOfOrder.hasStrictVariationDiminishingAt_of_weakSignChanges_lt`,
  `Matrix.IsTotallyNonnegOfOrder.hasWeakVariationDiminishingAt_of_weakSignChanges_lt`.
* Order-bounded and full characterizations:
  `Matrix.isTotallyPositiveOfOrder_iff_variationDiminishing`,
  `Matrix.isTotallyPositive_iff_variationDiminishing`,
  `Matrix.isTotallyNonnegOfOrder_iff_variationDiminishing`,
  `Matrix.isTotallyNonnegRect_iff_variationDiminishing`.
* Witnesses: `Matrix.exists_isTotallyPositiveOfOrder_abs_sub_lt_finTwo`,
  `Matrix.exists_isTotallyPositive_variationDiminishing_finTwo`,
  `Matrix.exists_isTotallyPositiveOfOrder_two_det_neg_variationDiminishing_finThree`.

## References

* Projesh Nath Choudhury, *Characterizing total positivity: Single vector tests via linear
  complementarity, sign non‐reversal and variation diminution*, arXiv:2103.05624 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Matrix BigOperators Topology

namespace Matrix

/-! ### 1. Alternating vectors, endpoint signs, and Pinkus duality -/

section AlternatingAndPinkus

section AltDefs

/-- A vector `x : Fin n → R` has **strictly alternating sign** if every coordinate is nonzero and
all adjacent coordinates satisfy `x i * x j < 0`. -/
def IsAlternatingVec {n : ℕ} {R : Type*} [Mul R] [Zero R] [LT R] (x : Fin n → R) : Prop :=
  (∀ i, x i ≠ 0) ∧ ∀ i j : Fin n, i.val + 1 = j.val → x i * x j < 0

theorem isAlternatingVec_def {n : ℕ} {R : Type*} [Mul R] [Zero R] [LT R] (x : Fin n → R) :
    IsAlternatingVec x ↔
      (∀ i, x i ≠ 0) ∧ ∀ i j : Fin n, i.val + 1 = j.val → x i * x j < 0 := Iff.rfl

theorem isAlternatingVec_iff {n : ℕ} {R : Type*} [Mul R] [Zero R] [LT R] (x : Fin n → R) :
    IsAlternatingVec x ↔
      (∀ i, x i ≠ 0) ∧ ∀ i j : Fin n, i.val + 1 = j.val → x i * x j < 0 := Iff.rfl

/-- Canonical alternating-sign vector `i ↦ (-1 : R) ^ i.val` on `Fin n`. -/
@[expose] def altVec (n : ℕ) {R : Type*} [Ring R] : Fin n → R := fun i ↦ (-1 : R) ^ i.val

theorem altVec_def (n : ℕ) {R : Type*} [Ring R] :
    (altVec n : Fin n → R) = fun i : Fin n ↦ (-1 : R) ^ i.val := rfl

@[simp, grind =]
theorem altVec_apply (n : ℕ) {R : Type*} [Ring R] (i : Fin n) :
    (altVec n : Fin n → R) i = (-1 : R) ^ i.val := rfl

private lemma neg_one_pow_mul_self_ring {R : Type*} [Ring R] (k : ℕ) :
    (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-- `Matrix.altVec n` has strictly alternating signs for every `n : ℕ` over a strictly ordered
ring. -/
theorem isAlternatingVec_altVec (n : ℕ) {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] : IsAlternatingVec (altVec n : Fin n → R) := by
  refine ⟨fun i ↦ pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero), fun i j hij ↦ ?_⟩
  rw [altVec_apply, altVec_apply, ← hij, pow_add, pow_one, ← mul_assoc,
    neg_one_pow_mul_self_ring, one_mul]
  exact neg_one_lt_zero

/-- Alternating sign flip `i ↦ (-1 : R) ^ i.val * x i` on `Fin n → R`. -/
@[expose] def altSign {n : ℕ} {R : Type*} [Ring R] (x : Fin n → R) : Fin n → R :=
  fun i ↦ (-1 : R) ^ i.val * x i

theorem altSign_def {n : ℕ} {R : Type*} [Ring R] (x : Fin n → R) :
    altSign x = fun i ↦ (-1 : R) ^ i.val * x i := rfl

@[simp, grind =]
theorem altSign_apply {n : ℕ} {R : Type*} [Ring R] (x : Fin n → R) (i : Fin n) :
    altSign x i = (-1 : R) ^ i.val * x i := rfl

@[simp, grind =]
theorem altSign_altSign {n : ℕ} {R : Type*} [Ring R] (x : Fin n → R) :
    altSign (altSign x) = x := by
  ext i
  rw [altSign_apply, altSign_apply, ← mul_assoc, neg_one_pow_mul_self_ring, one_mul]

@[simp]
theorem altSign_zero {n : ℕ} {R : Type*} [Ring R] : altSign (0 : Fin n → R) = 0 := by
  ext i; simp [altSign_apply]

@[simp]
theorem altSign_eq_zero_iff {n : ℕ} {R : Type*} [Ring R] (x : Fin n → R) :
    altSign x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by simpa [altSign_zero] using congrArg altSign h, fun h ↦ by simp [h]⟩

/-- Alternating sign flip commutes with scalar multiplication over a commutative ring. -/
theorem altSign_smul {n : ℕ} {R : Type*} [CommRing R] (c : R) (x : Fin n → R) :
    altSign (c • x) = c • altSign x := by
  ext i; simp [altSign_apply, mul_left_comm]

end AltDefs

section EndpointSignHelpers

/-- A strictly alternating vector on `Fin n` has `n - 1` weak sign changes. -/
theorem weakSignChanges_eq_sub_one_of_isAlternatingVec {n : ℕ} {R : Type*} [Ring R]
    [LinearOrder R] [IsStrictOrderedRing R] {x : Fin n → R} (hx : IsAlternatingVec x) :
    weakSignChanges x = n - 1 := by
  rw [isAlternatingVec_iff] at hx
  induction n with
  | zero => exact weakSignChanges_of_n_eq_zero x
  | succ m ih =>
    cases m with
    | zero => exact Nat.eq_zero_of_le_zero (weakSignChanges_le_sub_one x)
    | succ k =>
      have ih' := ih ⟨fun i ↦ hx.1 i.succ, fun i j hij ↦ hx.2 i.succ j.succ (by simpa using hij)⟩
      have hprod : SignType.sign (x 0) * SignType.sign (x 1) = -1 := by
        rw [← sign_mul]; exact sign_neg (hx.2 0 1 (by simp))
      have hfirst : List.firstSign (List.ofFn fun i : Fin (k + 1) ↦ x i.succ) =
          SignType.sign (x 1) := by
        rw [List.ofFn_succ, List.firstSign_cons_of_ne_zero _ (hx.1 (Fin.succ 0))]; rfl
      rw [weakSignChanges_def, List.ofFn_succ, List.signVariations_cons, hfirst, hprod,
        ite_eq_left rfl, ← weakSignChanges_def (fun i : Fin (k + 1) ↦ x i.succ), ih']
      omega

/-- `firstNonzeroSign x` equals `SignType.sign (x i₀)` at the earliest nonzero coordinate `i₀`. -/
theorem firstNonzeroSign_eq_sign_of_lt {n : ℕ} {R : Type*} [Zero R] [LinearOrder R]
    {x : Fin n → R} {i₀ : Fin n} (hi₀ : x i₀ ≠ 0) (hmin : ∀ i < i₀, x i = 0) :
    firstNonzeroSign x = SignType.sign (x i₀) := by
  have htake : List.firstSign ((List.ofFn x).take i₀.val) = 0 := by
    rw [List.firstSign_eq_zero_iff]; intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    simp only [List.length_take, List.length_ofFn, lt_min_iff] at hj
    rw [List.getElem_take, List.getElem_ofFn]
    exact hmin ⟨j, Nat.lt_trans hj.1 i₀.isLt⟩ hj.1
  rw [firstNonzeroSign_def, ← List.take_append_drop i₀.val (List.ofFn x),
    List.drop_eq_getElem_cons (by simp), List.getElem_ofFn, Fin.eta, List.firstSign_append,
    ite_eq_left htake, List.firstSign_cons_of_ne_zero _ hi₀]

/-- `lastNonzeroSign x` equals `SignType.sign (x i₁)` at the latest nonzero coordinate `i₁`. -/
theorem lastNonzeroSign_eq_sign_of_lt {n : ℕ} {R : Type*} [Zero R] [LinearOrder R]
    {x : Fin n → R} {i₁ : Fin n} (hi₁ : x i₁ ≠ 0) (hmax : ∀ i, i₁ < i → x i = 0) :
    lastNonzeroSign x = SignType.sign (x i₁) := by
  rw [← firstNonzeroSign_rev]
  simpa using firstNonzeroSign_eq_sign_of_lt (x := x ∘ Fin.rev) (i₀ := Fin.rev i₁)
    (by simpa using hi₁)
    fun i hi ↦ hmax (Fin.rev i) (Fin.rev_lt_rev.mp (by simpa using hi))

/-- If the zeroth entry of `x` is nonzero, then `firstNonzeroSign x = SignType.sign (x 0)`. -/
theorem firstNonzeroSign_eq_sign_zero_of_ne_zero {n : ℕ} {R : Type*} [Zero R] [LinearOrder R]
    (hn : 0 < n) {x : Fin n → R} (h0 : x ⟨0, hn⟩ ≠ 0) :
    firstNonzeroSign x = SignType.sign (x ⟨0, hn⟩) :=
  firstNonzeroSign_eq_sign_of_lt h0 fun _ hi ↦ absurd (Fin.lt_def.mp hi) (Nat.not_lt_zero _)

/-- If the last entry of `x` is nonzero, then `lastNonzeroSign x = SignType.sign (x (n - 1))`. -/
theorem lastNonzeroSign_eq_sign_last_of_ne_zero {n : ℕ} {R : Type*} [Zero R] [LinearOrder R]
    (hn : 0 < n) {x : Fin n → R} (hlast : x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≠ 0) :
    lastNonzeroSign x = SignType.sign (x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) :=
  lastNonzeroSign_eq_sign_of_lt hlast fun i hi ↦ by
    exfalso; have := i.isLt; change n - 1 < i.val at hi; omega

/-- When weak and strong sign variations agree on a nonzero vector, `firstNonzeroSign` equals
`firstStrongSign`. -/
theorem firstNonzeroSign_eq_firstStrongSign_of_weakSignChanges_eq_strongSignChanges
    {n : ℕ} {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {x : Fin n → R} (hx : x ≠ 0) (heq : weakSignChanges x = strongSignChanges x) :
    firstNonzeroSign x = firstStrongSign x := by
  obtain ⟨idx, θ, hidx, hpos⟩ :=
    (le_weakSignChanges_iff_exists_strictMono hx (weakSignChanges x)).mp le_rfl
  exact (sign_eq_firstNonzeroSign_of_weakSignChanges_eq rfl hidx hpos).symm.trans
    (sign_eq_firstStrongSign_of_strongSignChanges_eq hx heq.symm hidx fun j ↦ (hpos j).le)

/-- When weak and strong sign variations agree on a nonzero vector, `lastNonzeroSign` equals
`lastStrongSign`. -/
theorem lastNonzeroSign_eq_lastStrongSign_of_weakSignChanges_eq_strongSignChanges
    {n : ℕ} {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {x : Fin n → R} (hx : x ≠ 0) (heq : weakSignChanges x = strongSignChanges x) :
    lastNonzeroSign x = lastStrongSign x := by
  rw [lastNonzeroSign_eq_pow_mul_firstNonzeroSign, lastStrongSign_eq_pow_mul_firstStrongSign,
    heq, firstNonzeroSign_eq_firstStrongSign_of_weakSignChanges_eq_strongSignChanges hx heq]

end EndpointSignHelpers

section PinkusDuality

private lemma weakSignChanges_unitsInt_add_alt :
    ∀ (n : ℕ), 0 < n → ∀ (s : Fin n → ℤˣ),
      weakSignChanges (fun i ↦ (s i : ℤ)) +
        weakSignChanges (fun i ↦ (((-1 : ℤˣ) ^ i.val * s i : ℤˣ) : ℤ)) = n - 1
  | 0, hn, _ => absurd hn (lt_irrefl 0)
  | 1, _, s => by
    have h1 := weakSignChanges_le_sub_one (fun i : Fin 1 ↦ (s i : ℤ))
    have h2 := weakSignChanges_le_sub_one
      (fun i : Fin 1 ↦ (((-1 : ℤˣ) ^ i.val * s i : ℤˣ) : ℤ))
    omega
  | m + 2, _, s => by
    have ih := weakSignChanges_unitsInt_add_alt (m + 1) (Nat.succ_pos m) (s ∘ Fin.succ)
    have htail :
        (fun i : Fin (m + 1) ↦ (((-1 : ℤˣ) ^ i.succ.val * s i.succ : ℤˣ) : ℤ)) =
          -(fun i : Fin (m + 1) ↦ (((-1 : ℤˣ) ^ i.val * (s ∘ Fin.succ) i : ℤˣ) : ℤ)) := by
      ext i; simp only [Pi.neg_apply, Fin.val_succ, pow_succ, Units.val_mul, Units.val_neg,
        Units.val_one, Function.comp_apply]; ring
    have hs_tail : weakSignChanges (fun i : Fin (m + 1) ↦ (s i.succ : ℤ)) =
        weakSignChanges (fun i : Fin (m + 1) ↦ ((s ∘ Fin.succ) i : ℤ)) := rfl
    have halt_tail :
        weakSignChanges (fun i : Fin (m + 1) ↦ (((-1 : ℤˣ) ^ i.succ.val * s i.succ : ℤˣ) : ℤ)) =
          weakSignChanges
            (fun i : Fin (m + 1) ↦ (((-1 : ℤˣ) ^ i.val * (s ∘ Fin.succ) i : ℤˣ) : ℤ)) := by
      rw [htail, weakSignChanges_neg]
    have hs1_ne : (s (Fin.succ 0) : ℤ) ≠ 0 := Units.ne_zero _
    have ha1_ne : (((-1 : ℤˣ) ^ (Fin.succ 0 : Fin (m + 2)).val * s (Fin.succ 0) : ℤˣ) : ℤ) ≠ 0 :=
      Units.ne_zero _
    have hf1 : List.firstSign (List.ofFn fun i : Fin (m + 1) ↦ (s i.succ : ℤ)) =
        SignType.sign (s 1 : ℤ) := by
      rw [List.ofFn_succ, List.firstSign_cons_of_ne_zero _ hs1_ne]; rfl
    have hf2 : List.firstSign
        (List.ofFn fun i : Fin (m + 1) ↦ (((-1 : ℤˣ) ^ i.succ.val * s i.succ : ℤˣ) : ℤ)) =
        SignType.sign (((-1 : ℤˣ) ^ (1 : Fin (m + 2)).val * s 1 : ℤˣ) : ℤ) := by
      rw [List.ofFn_succ, List.firstSign_cons_of_ne_zero _ ha1_ne]; rfl
    have hsplit1 : weakSignChanges (fun i : Fin (m + 2) ↦ (s i : ℤ)) =
        (if SignType.sign (s 0 : ℤ) * SignType.sign (s 1 : ℤ) = -1 then 1 else 0) +
          weakSignChanges (fun i : Fin (m + 1) ↦ ((s ∘ Fin.succ) i : ℤ)) := by
      rw [weakSignChanges_def, List.ofFn_succ, List.signVariations_cons, hf1,
        ← weakSignChanges_def, hs_tail]
    have hsplit2 :
        weakSignChanges (fun i : Fin (m + 2) ↦ (((-1 : ℤˣ) ^ i.val * s i : ℤˣ) : ℤ)) =
          (if SignType.sign (((-1 : ℤˣ) ^ (0 : Fin (m + 2)).val * s 0 : ℤˣ) : ℤ) *
              SignType.sign (((-1 : ℤˣ) ^ (1 : Fin (m + 2)).val * s 1 : ℤˣ) : ℤ) = -1
            then 1 else 0) +
            weakSignChanges
              (fun i : Fin (m + 1) ↦ (((-1 : ℤˣ) ^ i.val * (s ∘ Fin.succ) i : ℤˣ) : ℤ)) := by
      rw [weakSignChanges_def, List.ofFn_succ, List.signVariations_cons, hf2,
        ← weakSignChanges_def, halt_tail]
    have hsum1 :
        (if SignType.sign (s 0 : ℤ) * SignType.sign (s 1 : ℤ) = -1 then 1 else 0) +
          (if SignType.sign (((-1 : ℤˣ) ^ (0 : Fin (m + 2)).val * s 0 : ℤˣ) : ℤ) *
              SignType.sign (((-1 : ℤˣ) ^ (1 : Fin (m + 2)).val * s 1 : ℤˣ) : ℤ) = -1
            then 1 else 0) = 1 := by
      rcases Int.units_eq_one_or (s 0) with h0 | h0 <;>
        rcases Int.units_eq_one_or (s 1) with h1 | h1 <;>
        simp [h0, h1]
    rw [hsplit1, hsplit2]
    omega

private lemma unitsInt_pos_of_isSignCompletion {n : ℕ} {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {x : Fin n → R} {s : Fin n → ℤˣ} (hs : IsSignCompletion x s)
    {k : Fin n} (hk : x k ≠ 0) : 0 < ((s k : ℤ) : R) * x k := by
  have hsg := hs k hk
  rcases Int.units_eq_one_or (s k) with h | h <;> rw [h] at hsg ⊢
  · rw [Units.val_one, Int.cast_one, one_mul, ← sign_eq_one_iff]; exact hsg
  · rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, neg_pos,
      ← sign_eq_neg_one_iff]; exact hsg

private lemma isSignCompletion_of_unitsInt_pos {n : ℕ} {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {x : Fin n → R} {s : Fin n → ℤˣ}
    (hpos : ∀ i : Fin n, x i ≠ 0 → 0 < ((s i : ℤ) : R) * x i) : IsSignCompletion x s := by
  intro i hi
  have hp := hpos i hi
  rcases Int.units_eq_one_or (s i) with h | h <;> rw [h] at hp ⊢
  · simp only [Units.val_one, Int.cast_one, one_mul] at hp ⊢; exact sign_pos hp
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
      neg_pos] at hp ⊢; exact sign_neg hp

private lemma weakSignChanges_altSign_le_of_isSignCompletion {n : ℕ} {R : Type*} [Ring R]
    [LinearOrder R] [IsStrictOrderedRing R] {x : Fin n → R} {s : Fin n → ℤˣ}
    (hs : IsSignCompletion x s) :
    weakSignChanges (altSign x) ≤
      weakSignChanges (fun i ↦ (((-1 : ℤˣ) ^ i.val * s i : ℤˣ) : ℤ)) := by
  by_cases hax : altSign x = 0
  · rw [hax, weakSignChanges_zero]; exact Nat.zero_le _
  · obtain ⟨idx, θ, hidx, hpos⟩ :=
      (le_weakSignChanges_iff_exists_strictMono hax (weakSignChanges (altSign x))).mp le_rfl
    have hs_ne : (fun i : Fin n ↦ (((-1 : ℤˣ) ^ i.val * s i : ℤˣ) : ℤ)) ≠ 0 := fun h0 ↦ by
      have hp := hpos 0; have hi := congrFun h0 (idx 0); exact Units.ne_zero _ hi
    refine (le_weakSignChanges_iff_exists_strictMono hs_ne _).mpr ⟨idx, θ, hidx, fun j ↦ ?_⟩
    have hj := hpos j
    have hx_ne : x (idx j) ≠ 0 := fun h0 ↦ by
      simp [altSign_apply, h0] at hj
    have hcomp : SignType.sign (x (idx j)) = SignType.sign (s (idx j) : ℤ) := hs (idx j) hx_ne
    have hsign_alt :
        SignType.sign ((θ : R) * (-1 : R) ^ j.val * altSign x (idx j)) = 1 := sign_pos hj
    rw [altSign_apply, sign_mul, sign_mul, sign_mul, sign_intCast, sign_pow, sign_pow,
      Left.sign_neg, sign_one, hcomp] at hsign_alt
    rw [← sign_eq_one_iff, sign_mul, sign_mul, sign_intCast, sign_pow, Left.sign_neg, sign_one,
      Units.val_mul, sign_mul, Units.val_pow_eq_pow_val, sign_pow, Units.val_neg, Units.val_one,
      Left.sign_neg, sign_one]
    simpa [mul_assoc, mul_left_comm] using hsign_alt

/-- **Pinkus duality identity**: for any nonzero vector `x : Fin n → R` over a strictly ordered
ring, `strongSignChanges x + weakSignChanges (altSign x) = n - 1`. -/
theorem strongSignChanges_add_weakSignChanges_altSign {n : ℕ} {R : Type*} [Ring R]
    [LinearOrder R] [IsStrictOrderedRing R] {x : Fin n → R} (hx : x ≠ 0) :
    strongSignChanges x + weakSignChanges (altSign x) = n - 1 := by
  have hn : 0 < n := by
    by_contra h0; have hn0 : n = 0 := by omega
    subst hn0; exact hx (Subsingleton.elim x 0)
  have hle : strongSignChanges x + weakSignChanges (altSign x) ≤ n - 1 := by
    obtain ⟨s, hs, hmax⟩ := exists_isSignCompletion_strongSignChanges hx
    have hsum := weakSignChanges_unitsInt_add_alt n hn s
    have hw := weakSignChanges_altSign_le_of_isSignCompletion hs
    omega
  have hge : n - 1 ≤ strongSignChanges x + weakSignChanges (altSign x) := by
    have hax : altSign x ≠ 0 := mt (altSign_eq_zero_iff x).mp hx
    let w := weakSignChanges (altSign x)
    obtain ⟨σ, s, _, hs_mono, hs0, hslast, hs_sign, _⟩ := exists_signBlockPartition hax
    let blkSet : Fin n → Finset (Fin (w + 1)) :=
      fun k ↦ Finset.univ.filter fun b : Fin (w + 1) ↦ s b.castSucc ≤ k.val
    have hblk_ne (k : Fin n) : (blkSet k).Nonempty :=
      ⟨0, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [Fin.castSucc_zero, hs0]; exact Nat.zero_le _⟩⟩
    let b₀ : Fin n → Fin (w + 1) := fun k ↦ (blkSet k).max' (hblk_ne k)
    have hs_le (k : Fin n) : s (b₀ k).castSucc ≤ k.val :=
      (Finset.mem_filter.mp (Finset.max'_mem (blkSet k) (hblk_ne k))).2
    have hs_lt (k : Fin n) : k.val < s (b₀ k).succ := by
      by_contra hge_k; push Not at hge_k
      by_cases hlast : b₀ k = Fin.last w
      · have h1 : s (b₀ k).succ = n := by
          rw [hlast]; simpa [Fin.succ_last] using hslast
        have hk2 := k.isLt; omega
      · have hb_lt : (b₀ k).val < w := lt_of_le_of_ne (Fin.is_le (b₀ k)) (fun h ↦
          hlast (Fin.ext h))
        let b' : Fin (w + 1) := ⟨(b₀ k).val + 1, by omega⟩
        have hb'_mem : b' ∈ blkSet k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge_k⟩
        have hb'_le : b' ≤ b₀ k := Finset.le_max' (blkSet k) b' hb'_mem
        change (b₀ k).val + 1 ≤ (b₀ k).val at hb'_le; omega
    have hb₀_mono : Monotone b₀ := fun k₁ k₂ hk ↦
      Finset.le_max' (blkSet k₂) (b₀ k₁)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hs_le k₁).trans hk⟩)
    let t : Fin n → ℤˣ := fun k ↦ σ * (-1 : ℤˣ) ^ (b₀ k).val * (-1 : ℤˣ) ^ k.val
    have ht_comp : IsSignCompletion x t := isSignCompletion_of_unitsInt_pos fun k hk ↦ by
      have hnonneg := hs_sign (b₀ k) k (hs_le k) (hs_lt k)
      have heq :
          ((σ : ℤ) : R) * (-1 : R) ^ (b₀ k).val * altSign x k = ((t k : ℤ) : R) * x k := by
        simp only [t, altSign_apply, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg,
          Units.val_one, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, mul_assoc]
      rw [heq] at hnonneg
      exact lt_of_le_of_ne hnonneg (mul_ne_zero (by exact_mod_cast Units.ne_zero (t k)) hk).symm
    have halt_t : ∀ k : Fin n, (((-1 : ℤˣ) ^ k.val * t k : ℤˣ) : ℤ) =
        ((σ * (-1 : ℤˣ) ^ (b₀ k).val : ℤˣ) : ℤ) := by
      intro k; simp only [t]
      have hsq : (-1 : ℤˣ) ^ k.val * (-1 : ℤˣ) ^ k.val = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      congr 1
      rw [mul_comm ((-1 : ℤˣ) ^ k.val), mul_assoc, hsq, mul_one]
    have hw_le :
        weakSignChanges (fun k : Fin n ↦ (((-1 : ℤˣ) ^ k.val * t k : ℤˣ) : ℤ)) ≤ w := by
      by_contra hgt; push Not at hgt
      have hu_ne : (fun k : Fin n ↦ (((-1 : ℤˣ) ^ k.val * t k : ℤˣ) : ℤ)) ≠ 0 := fun h0 ↦
        Units.ne_zero _ (congrFun h0 ⟨0, hn⟩)
      obtain ⟨idx, θ, hidx, hpos⟩ :=
        (le_weakSignChanges_iff_exists_strictMono hu_ne (w + 1)).mp hgt
      have hstrict : StrictMono (b₀ ∘ idx) := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
        refine lt_of_le_of_ne (hb₀_mono (hidx (Fin.castSucc_lt_succ (i := j))).le) fun heq ↦ ?_
        have hj1 := hpos j.castSucc; have hj2 := hpos j.succ
        simp only [halt_t] at hj1 hj2
        change 0 < (θ : ℤ) * (-1 : ℤ) ^ j.val *
            ((σ * (-1 : ℤˣ) ^ (b₀ (idx j.castSucc)).val : ℤˣ) : ℤ)
          at hj1
        change 0 < (θ : ℤ) * (-1 : ℤ) ^ (j.val + 1) *
            ((σ * (-1 : ℤˣ) ^ (b₀ (idx j.succ)).val : ℤˣ) : ℤ)
          at hj2
        dsimp only [Function.comp_apply] at heq
        rw [← heq] at hj2
        have hmul := mul_pos hj1 hj2
        have hneg :
            ((θ : ℤ) * (-1 : ℤ) ^ j.val *
                ((σ * (-1 : ℤˣ) ^ (b₀ (idx j.castSucc)).val : ℤˣ) : ℤ)) *
              ((θ : ℤ) * (-1 : ℤ) ^ (j.val + 1) *
                ((σ * (-1 : ℤˣ) ^ (b₀ (idx j.castSucc)).val : ℤˣ) : ℤ)) =
            -(((θ : ℤ) * ((σ * (-1 : ℤˣ) ^ (b₀ (idx j.castSucc)).val : ℤˣ) : ℤ)) ^ 2 *
              ((-1 : ℤ) ^ j.val) ^ 2) := by rw [pow_succ]; ring
        rw [hneg] at hmul
        nlinarith [sq_nonneg ((θ : ℤ) * ((σ * (-1 : ℤˣ) ^ (b₀ (idx j.castSucc)).val : ℤˣ) : ℤ)),
          sq_nonneg ((-1 : ℤ) ^ j.val)]
      have hcard := Fintype.card_le_of_injective _ hstrict.injective
      simp only [Fintype.card_fin] at hcard; omega
    have hsum_t := weakSignChanges_unitsInt_add_alt n hn t
    have hle_strong := weakSignChanges_le_strongSignChanges_of_isSignCompletion hx ht_comp
    omega
  omega

/-- The standard basis vector `Pi.single j 1` in `Fin n → R` has `strongSignChanges = n - 1`. -/
theorem strongSignChanges_single {n : ℕ} {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] (j : Fin n) :
    strongSignChanges (Pi.single j (1 : R)) = n - 1 := by
  have hne : (Pi.single j (1 : R) : Fin n → R) ≠ 0 := fun h0 ↦
    one_ne_zero (by simpa using congrFun h0 j : (1 : R) = 0)
  have halt : altSign (Pi.single j (1 : R)) = (-1 : R) ^ j.val • Pi.single j (1 : R) := by
    ext i; by_cases hij : i = j
    · subst hij; simp [altSign_apply]
    · simp [altSign_apply, hij]
  have hdual := strongSignChanges_add_weakSignChanges_altSign hne
  rw [halt, weakSignChanges_smul_of_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)),
    weakSignChanges_single] at hdual
  omega

end PinkusDuality

end AlternatingAndPinkus

/-! ### 2. Whitney's density theorem for `IsTotallyNonnegOfOrder` -/

section WhitneyDensity

private lemma card_le_min_fin {m n k : ℕ} {r : Fin k → Fin m} {c : Fin k → Fin n}
    (hr : StrictMono r) (hc : StrictMono c) : k ≤ min m n :=
  le_min (by simpa [Fintype.card_fin] using Fintype.card_le_of_injective r hr.injective)
    (by simpa [Fintype.card_fin] using Fintype.card_le_of_injective c hc.injective)

private lemma strictMono_orderEmb_eq_self {m k : ℕ} {f : Fin k → Fin m} (hf : StrictMono f) :
    ⇑((Finset.univ.image f).orderEmbOfFin
      (by rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin])) =
      f :=
  ((Finset.univ.image f).orderEmbOfFin _).strictMono.eq_of_range_eq hf
    (by ext x; simp [Finset.range_orderEmbOfFin])

private lemma gaussKernel_mul_tpOfOrder {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsTotallyNonnegOfOrder k)
    (hnz : ∃ (rows : Fin (min k (min m n)) → Fin m) (cols : Fin (min k (min m n)) → Fin n),
      StrictMono rows ∧ StrictMono cols ∧ (A.submatrix rows cols).det ≠ 0)
    {t : ℝ} (ht : 0 < t) : (gaussKernel m t * A * gaussKernel n t).IsTotallyPositiveOfOrder k := by
  have hGm := isTotallyPositive_gaussKernel m ht; have hGn := isTotallyPositive_gaussKernel n ht
  intro j hjk rows cols hrows hcols
  obtain ⟨u₀, s₀, hu₀, hs₀, hdet₀⟩ := exists_nonzero_minor_of_le
    (le_min hjk (card_le_min_fin hrows hcols)) hnz
  rw [det_submatrix_mul_eq_sum_powersetCard (gaussKernel m t * A) (gaussKernel n t) rows cols,
    Finset.sum_congr rfl fun s _ ↦ by
      rw [det_submatrix_mul_eq_sum_powersetCard (gaussKernel m t) A rows
        (s.val.orderEmbOfFin s.property), Finset.sum_mul]]
  have hnn : ∀ (s : {s : Finset (Fin n) // s.card = j}) (u : {u : Finset (Fin m) // u.card = j}),
      0 ≤ ((gaussKernel m t).submatrix rows (u.val.orderEmbOfFin u.property)).det *
        (A.submatrix (u.val.orderEmbOfFin u.property) (s.val.orderEmbOfFin s.property)).det *
        ((gaussKernel n t).submatrix (s.val.orderEmbOfFin s.property) cols).det := fun s u ↦
    mul_nonneg (mul_nonneg (hGm hrows (u.val.orderEmbOfFin u.property).strictMono).le
      (hA hjk (u.val.orderEmbOfFin u.property).strictMono
        (s.val.orderEmbOfFin s.property).strictMono))
      (hGn (s.val.orderEmbOfFin s.property).strictMono hcols).le
  let u₀' : {u : Finset (Fin m) // u.card = j} :=
    ⟨Finset.univ.image u₀, by rw [Finset.card_image_of_injective _ hu₀.injective]; simp⟩
  let s₀' : {s : Finset (Fin n) // s.card = j} :=
    ⟨Finset.univ.image s₀, by rw [Finset.card_image_of_injective _ hs₀.injective]; simp⟩
  refine Finset.sum_pos' (fun s _ ↦ Finset.sum_nonneg fun u _ ↦ hnn s u)
    ⟨s₀', Finset.mem_univ _, Finset.sum_pos' (fun u _ ↦ hnn s₀' u) ⟨u₀', Finset.mem_univ _, ?_⟩⟩
  rw [strictMono_orderEmb_eq_self hu₀, strictMono_orderEmb_eq_self hs₀]
  exact mul_pos (mul_pos (hGm hrows hu₀) (lt_of_le_of_ne (hA hjk hu₀ hs₀) hdet₀.symm))
    (hGn hs₀ hcols)

/-- **Whitney's density theorem (entrywise form)**: every real `m × n` matrix totally nonnegative
of order `k` can be approximated arbitrarily closely entrywise by a matrix totally positive of
order `k`. -/
theorem exists_isTotallyPositiveOfOrder_abs_sub_lt {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsTotallyNonnegOfOrder k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : Matrix (Fin m) (Fin n) ℝ,
      B.IsTotallyPositiveOfOrder k ∧ ∀ i j, |B i j - A i j| < δ := by
  by_cases hnz : ∃ (rows : Fin (min k (min m n)) → Fin m) (cols : Fin (min k (min m n)) → Fin n),
      StrictMono rows ∧ StrictMono cols ∧ (A.submatrix rows cols).det ≠ 0
  · let f : ℝ → Matrix (Fin m) (Fin n) ℝ := fun t ↦ gaussKernel m t * A * gaussKernel n t
    have hf_tend : Filter.Tendsto f Filter.atTop (nhds A) := by
      have hcont : Continuous fun p : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
          p.1 * A * p.2 := (continuous_fst.matrix_mul continuous_const).matrix_mul continuous_snd
      have hlim := (hcont.tendsto (1, 1)).comp
        ((tendsto_gaussKernel_atTop m).prodMk_nhds (tendsto_gaussKernel_atTop n))
      have hlim' : Filter.Tendsto f Filter.atTop
          (nhds ((1 : Matrix (Fin m) (Fin m) ℝ) * A * (1 : Matrix (Fin n) (Fin n) ℝ))) := hlim
      simpa using hlim'
    have hev : ∀ p : Fin m × Fin n, ∀ᶠ t in Filter.atTop, |f t p.1 p.2 - A p.1 p.2| < δ := by
      intro ⟨i, j⟩
      have hc : Continuous fun X : Matrix (Fin m) (Fin n) ℝ ↦ |X i j - A i j| :=
        ((continuous_apply_apply i j).sub continuous_const).abs
      exact (hc.continuousAt.tendsto.comp hf_tend).eventually (eventually_lt_nhds (by simpa))
    obtain ⟨t, ht, hdist⟩ :=
      ((Filter.eventually_gt_atTop (0 : ℝ)).and (Filter.eventually_all.mpr hev)).exists
    exact ⟨f t, gaussKernel_mul_tpOfOrder hA hnz ht, fun i j ↦ hdist (i, j)⟩
  · have hTN : A.IsTotallyNonnegRect := fun j rows cols hrows hcols ↦ by
      by_cases hjk : j ≤ k
      · exact hA hjk hrows hcols
      · have hj_le := card_le_min_fin hrows hcols
        rw [show (A.submatrix rows cols).det = 0 from by
          by_contra hdet; exact hnz (exists_nonzero_minor_of_le (show min k (min m n) ≤ j by omega)
            ⟨rows, cols, hrows, hcols, hdet⟩)]
    obtain ⟨B, hB_ssr, hdist⟩ := exists_isStrictlySignRegularWith_abs_sub_lt
      ((isSignRegularWith_one_iff_isTotallyNonnegRect A).mpr hTN) hδ
    exact ⟨B, ((isStrictlySignRegularWith_one_iff_isTotallyPositive B).mp hB_ssr).ofOrder k, hdist⟩

/-- **Whitney's density theorem (sequential form)**: every real `m × n` matrix totally nonnegative
of order `k` is the limit of a sequence of matrices totally positive of order `k`. -/
theorem exists_tendsto_isTotallyPositiveOfOrder {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsTotallyNonnegOfOrder k) :
    ∃ B : ℕ → Matrix (Fin m) (Fin n) ℝ,
      (∀ l, (B l).IsTotallyPositiveOfOrder k) ∧ Filter.Tendsto B Filter.atTop (nhds A) := by
  choose B hB_tp hB_dist using fun l : ℕ ↦
    exists_isTotallyPositiveOfOrder_abs_sub_lt hA (by positivity : (0 : ℝ) < 1 / ((l : ℝ) + 1))
  refine ⟨B, hB_tp, (continuous_matrix fun i j ↦ continuous_apply_apply i j).continuousAt.tendsto
    |>.comp (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_)⟩
  rw [Metric.tendsto_nhds]; intro δ hδ; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine Filter.eventually_atTop.mpr ⟨N, fun l hl ↦ ?_⟩
  rw [Real.dist_eq]
  exact (hB_dist l i j).trans ((one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hl 1)).trans_lt hN)

/-- The set of real `m × n` matrices totally nonnegative of order `k` is closed. -/
theorem isClosed_isTotallyNonnegOfOrder (m n k : ℕ) :
    IsClosed {A : Matrix (Fin m) (Fin n) ℝ | A.IsTotallyNonnegOfOrder k} := by
  rw [show {A : Matrix (Fin m) (Fin n) ℝ | A.IsTotallyNonnegOfOrder k} =
      ⋂ (j : {j : ℕ // j ≤ k}) (r : {r : Fin j.val → Fin m // StrictMono r})
        (c : {c : Fin j.val → Fin n // StrictMono c}),
        (fun A : Matrix (Fin m) (Fin n) ℝ ↦ (A.submatrix r.val c.val).det) ⁻¹' Set.Ici 0 from by
    ext A; simp only [Set.mem_ofPred_eq, isTotallyNonnegOfOrder_def, Set.mem_iInter,
      Set.mem_preimage, Set.mem_Ici, Subtype.forall]
    exact ⟨fun h j hj r hr c hc ↦ h hj hr hc, fun h j hj r c hr hc ↦ h j hj r hr c hc⟩]
  exact isClosed_iInter fun _ ↦ isClosed_iInter fun r ↦ isClosed_iInter fun c ↦
    isClosed_Ici.preimage (Continuous.matrix_det (continuous_id.matrix_submatrix r.val c.val))

/-- The closure of the set of real `m × n` matrices totally positive of order `k` equals the set of
matrices totally nonnegative of order `k`. -/
theorem closure_isTotallyPositiveOfOrder (m n k : ℕ) :
    closure {A : Matrix (Fin m) (Fin n) ℝ | A.IsTotallyPositiveOfOrder k} =
      {A : Matrix (Fin m) (Fin n) ℝ | A.IsTotallyNonnegOfOrder k} :=
  Set.Subset.antisymm ((isClosed_isTotallyNonnegOfOrder m n k).closure_subset_iff.mpr
    fun _ hA ↦ hA.isTotallyNonnegOfOrder) fun _ hA ↦
      let ⟨_, hB_tp, hB_tend⟩ := exists_tendsto_isTotallyPositiveOfOrder hA
      mem_closure_of_tendsto hB_tend (Filter.Eventually.of_forall hB_tp)

/-- **Whitney's density theorem (topological form)**: real `m × n` matrices totally positive of
order `k` form a dense subset of all matrices totally nonnegative of order `k`. -/
theorem dense_isTotallyPositiveOfOrder (m n k : ℕ) :
    Dense {B : {A : Matrix (Fin m) (Fin n) ℝ | A.IsTotallyNonnegOfOrder k} |
      B.val.IsTotallyPositiveOfOrder k} := by
  rw [dense_iff_closure_eq]; ext ⟨A, hA⟩; simp only [Set.mem_univ, iff_true]
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage,
    show Subtype.val '' {B : {A : Matrix (Fin m) (Fin n) ℝ | A.IsTotallyNonnegOfOrder k} |
        B.val.IsTotallyPositiveOfOrder k} =
      {B : Matrix (Fin m) (Fin n) ℝ | B.IsTotallyPositiveOfOrder k} from by
      ext B; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
        exists_eq_right]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.isTotallyNonnegOfOrder, h⟩⟩,
    closure_isTotallyPositiveOfOrder]
  exact hA

/-- Full-order entrywise Whitney density: every real totally nonnegative `m × n` matrix can be
approximated arbitrarily closely entrywise by a totally positive matrix. -/
theorem exists_isTotallyPositive_abs_sub_lt {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsTotallyNonnegRect) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : Matrix (Fin m) (Fin n) ℝ, B.IsTotallyPositive ∧ ∀ i j, |B i j - A i j| < δ :=
  let ⟨B, hB, hdist⟩ := exists_isTotallyPositiveOfOrder_abs_sub_lt (hA.ofOrder (min m n)) hδ
  ⟨B, (isTotallyPositive_iff_ofOrder B le_rfl).mpr hB, hdist⟩

/-- Full-order sequential Whitney density: every real totally nonnegative `m × n` matrix is the
limit of a sequence of totally positive matrices. -/
theorem exists_tendsto_isTotallyPositive {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsTotallyNonnegRect) :
    ∃ B : ℕ → Matrix (Fin m) (Fin n) ℝ,
      (∀ l, (B l).IsTotallyPositive) ∧ Filter.Tendsto B Filter.atTop (nhds A) :=
  let ⟨B, hB, htend⟩ := exists_tendsto_isTotallyPositiveOfOrder (hA.ofOrder (min m n))
  ⟨B, fun l ↦ (isTotallyPositive_iff_ofOrder (B l) le_rfl).mpr (hB l), htend⟩

end WhitneyDensity

/-! ### 3. Variation-diminishing predicates and submatrix inheritance -/

section VariationDiminishingDefs

section BasicVD

variable {m n : ℕ} {R : Type*} [Semiring R] [LinearOrder R]

/-- A matrix `A : Matrix (Fin m) (Fin n) R` satisfies the **strict variation diminishing property**
at `x : Fin n → R` if `strongSignChanges (A *ᵥ x) ≤ weakSignChanges x`, and whenever equality holds
with `A *ᵥ x ≠ 0`, `firstStrongSign (A *ᵥ x) = firstNonzeroSign x` and
`lastStrongSign (A *ᵥ x) = lastNonzeroSign x`. -/
def HasStrictVariationDiminishingAt (A : Matrix (Fin m) (Fin n) R) (x : Fin n → R) : Prop :=
  strongSignChanges (A *ᵥ x) ≤ weakSignChanges x ∧
    (strongSignChanges (A *ᵥ x) = weakSignChanges x → A *ᵥ x ≠ 0 →
      firstStrongSign (A *ᵥ x) = firstNonzeroSign x ∧
        lastStrongSign (A *ᵥ x) = lastNonzeroSign x)

theorem hasStrictVariationDiminishingAt_def (A : Matrix (Fin m) (Fin n) R) (x : Fin n → R) :
    A.HasStrictVariationDiminishingAt x ↔
      strongSignChanges (A *ᵥ x) ≤ weakSignChanges x ∧
        (strongSignChanges (A *ᵥ x) = weakSignChanges x → A *ᵥ x ≠ 0 →
          firstStrongSign (A *ᵥ x) = firstNonzeroSign x ∧
            lastStrongSign (A *ᵥ x) = lastNonzeroSign x) := Iff.rfl

theorem hasStrictVariationDiminishingAt_iff {A : Matrix (Fin m) (Fin n) R} {x : Fin n → R} :
    A.HasStrictVariationDiminishingAt x ↔
      strongSignChanges (A *ᵥ x) ≤ weakSignChanges x ∧
        (strongSignChanges (A *ᵥ x) = weakSignChanges x → A *ᵥ x ≠ 0 →
          firstStrongSign (A *ᵥ x) = firstNonzeroSign x ∧
            lastStrongSign (A *ᵥ x) = lastNonzeroSign x) := Iff.rfl

/-- A matrix `A : Matrix (Fin m) (Fin n) R` satisfies the **weak variation diminishing property** at
`x : Fin n → R` if `weakSignChanges (A *ᵥ x) ≤ weakSignChanges x`, and whenever equality holds with
`A *ᵥ x ≠ 0`, `firstNonzeroSign (A *ᵥ x) = firstNonzeroSign x` and
`lastNonzeroSign (A *ᵥ x) = lastNonzeroSign x`. -/
def HasWeakVariationDiminishingAt (A : Matrix (Fin m) (Fin n) R) (x : Fin n → R) : Prop :=
  weakSignChanges (A *ᵥ x) ≤ weakSignChanges x ∧
    (weakSignChanges (A *ᵥ x) = weakSignChanges x → A *ᵥ x ≠ 0 →
      firstNonzeroSign (A *ᵥ x) = firstNonzeroSign x ∧
        lastNonzeroSign (A *ᵥ x) = lastNonzeroSign x)

theorem hasWeakVariationDiminishingAt_def (A : Matrix (Fin m) (Fin n) R) (x : Fin n → R) :
    A.HasWeakVariationDiminishingAt x ↔
      weakSignChanges (A *ᵥ x) ≤ weakSignChanges x ∧
        (weakSignChanges (A *ᵥ x) = weakSignChanges x → A *ᵥ x ≠ 0 →
          firstNonzeroSign (A *ᵥ x) = firstNonzeroSign x ∧
            lastNonzeroSign (A *ᵥ x) = lastNonzeroSign x) := Iff.rfl

theorem hasWeakVariationDiminishingAt_iff {A : Matrix (Fin m) (Fin n) R} {x : Fin n → R} :
    A.HasWeakVariationDiminishingAt x ↔
      weakSignChanges (A *ᵥ x) ≤ weakSignChanges x ∧
        (weakSignChanges (A *ᵥ x) = weakSignChanges x → A *ᵥ x ≠ 0 →
          firstNonzeroSign (A *ᵥ x) = firstNonzeroSign x ∧
            lastNonzeroSign (A *ᵥ x) = lastNonzeroSign x) := Iff.rfl

/-- Every matrix satisfies the weak variation diminishing property at the zero vector. -/
theorem hasWeakVariationDiminishingAt_zero (A : Matrix (Fin m) (Fin n) R) :
    A.HasWeakVariationDiminishingAt 0 := by
  simp [hasWeakVariationDiminishingAt_def]

/-- Strict variation diminution passes to every monotone submatrix via zero-extension `extendZero`
of the input vector. -/
theorem HasStrictVariationDiminishingAt.submatrix {m' n' : ℕ} {A : Matrix (Fin m) (Fin n) R}
    {rows : Fin m' → Fin m} {cols : Fin n' → Fin n} (hrows : StrictMono rows)
    (hcols : StrictMono cols) {v : Fin n' → R}
    (h : A.HasStrictVariationDiminishingAt (extendZero cols v)) :
    (A.submatrix rows cols).HasStrictVariationDiminishingAt v := by
  let x : Fin n → R := extendZero cols v
  have hsc_x : weakSignChanges x = weakSignChanges v := weakSignChanges_extendZero hcols v
  have hcomp : (A *ᵥ x) ∘ rows = A.submatrix rows cols *ᵥ v :=
    mulVec_extendZero_comp A rows hcols.injective v
  refine ⟨by
      rw [← hcomp, ← hsc_x]
      exact (strongSignChanges_comp_strictMono_le (A *ᵥ x) hrows).trans h.1,
    fun heq hne ↦ ?_⟩
  have hcomp_ne : (A *ᵥ x) ∘ rows ≠ 0 := by rwa [hcomp]
  have hAx_ne : A *ᵥ x ≠ 0 := fun h0 ↦ hcomp_ne (by simp [h0])
  have hmax_x : strongSignChanges (A *ᵥ x) = weakSignChanges x :=
    le_antisymm h.1 (by
      rw [hsc_x, ← heq, ← hcomp]
      exact strongSignChanges_comp_strictMono_le (A *ᵥ x) hrows)
  have hmax_eq : strongSignChanges ((A *ᵥ x) ∘ rows) = strongSignChanges (A *ᵥ x) := by
    rw [hcomp, heq, ← hsc_x, ← hmax_x]
  obtain ⟨hf, hl⟩ := h.2 hmax_x hAx_ne
  rw [← hcomp, firstStrongSign_comp_strictMono_eq_of_eq hrows hcomp_ne hmax_eq,
    lastStrongSign_comp_strictMono_eq_of_eq hrows hcomp_ne hmax_eq, hf, hl,
    firstNonzeroSign_extendZero hcols v, lastNonzeroSign_extendZero hcols v]
  exact ⟨rfl, rfl⟩

/-- Weak variation diminution passes to every monotone submatrix via zero-extension `extendZero` of
the input vector. -/
theorem HasWeakVariationDiminishingAt.submatrix {m' n' : ℕ} {A : Matrix (Fin m) (Fin n) R}
    {rows : Fin m' → Fin m} {cols : Fin n' → Fin n} (hrows : StrictMono rows)
    (hcols : StrictMono cols) {v : Fin n' → R}
    (h : A.HasWeakVariationDiminishingAt (extendZero cols v)) :
    (A.submatrix rows cols).HasWeakVariationDiminishingAt v := by
  let x : Fin n → R := extendZero cols v
  have hsc_x : weakSignChanges x = weakSignChanges v := weakSignChanges_extendZero hcols v
  have hcomp : (A *ᵥ x) ∘ rows = A.submatrix rows cols *ᵥ v :=
    mulVec_extendZero_comp A rows hcols.injective v
  refine ⟨by
      rw [← hcomp, ← hsc_x]
      exact (weakSignChanges_comp_strictMono_le (A *ᵥ x) hrows).trans h.1,
    fun heq hne ↦ ?_⟩
  have hcomp_ne : (A *ᵥ x) ∘ rows ≠ 0 := by rwa [hcomp]
  have hAx_ne : A *ᵥ x ≠ 0 := fun h0 ↦ hcomp_ne (by simp [h0])
  have hmin_x : weakSignChanges (A *ᵥ x) = weakSignChanges x :=
    le_antisymm h.1 (by
      rw [hsc_x, ← heq, ← hcomp]
      exact weakSignChanges_comp_strictMono_le (A *ᵥ x) hrows)
  have hmin_eq : weakSignChanges ((A *ᵥ x) ∘ rows) = weakSignChanges (A *ᵥ x) := by
    rw [hcomp, heq, ← hsc_x, ← hmin_x]
  obtain ⟨hf, hl⟩ := h.2 hmin_x hAx_ne
  rw [← hcomp, firstNonzeroSign_comp_strictMono_eq_of_eq hrows hcomp_ne hmin_eq,
    lastNonzeroSign_comp_strictMono_eq_of_eq hrows hcomp_ne hmin_eq, hf, hl,
    firstNonzeroSign_extendZero hcols v, lastNonzeroSign_extendZero hcols v]
  exact ⟨rfl, rfl⟩

end BasicVD

section RingVD

variable {m n : ℕ} {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Strict variation diminution at `x` implies weak variation diminution at `x`. -/
theorem HasStrictVariationDiminishingAt.hasWeakVariationDiminishingAt
    {A : Matrix (Fin m) (Fin n) R} {x : Fin n → R} (h : A.HasStrictVariationDiminishingAt x) :
    A.HasWeakVariationDiminishingAt x := by
  refine ⟨(weakSignChanges_le_strongSignChanges _).trans h.1, fun heq hne ↦ ?_⟩
  have hmax := le_antisymm h.1 (heq ▸ weakSignChanges_le_strongSignChanges _)
  obtain ⟨hf, hl⟩ := h.2 hmax hne
  exact ⟨(firstNonzeroSign_eq_firstStrongSign_of_weakSignChanges_eq_strongSignChanges hne
      (heq.trans hmax.symm)).trans hf,
    (lastNonzeroSign_eq_lastStrongSign_of_weakSignChanges_eq_strongSignChanges hne
      (heq.trans hmax.symm)).trans hl⟩

private lemma hasStrictVariationDiminishingAt_neg {A : Matrix (Fin m) (Fin n) R} {x : Fin n → R}
    (h : A.HasStrictVariationDiminishingAt x) : A.HasStrictVariationDiminishingAt (-x) := by
  rw [hasStrictVariationDiminishingAt_def, mulVec_neg, strongSignChanges_neg,
    weakSignChanges_neg]
  refine ⟨h.1, fun heq hne ↦ ?_⟩
  obtain ⟨hf, hl⟩ := h.2 heq fun h0 ↦ hne (by simp [h0])
  simp [firstStrongSign_neg, lastStrongSign_neg, firstNonzeroSign_neg, lastNonzeroSign_neg, hf, hl]

/-- Negation preserves `Matrix.HasStrictVariationDiminishingAt`. -/
theorem hasStrictVariationDiminishingAt_neg_iff (A : Matrix (Fin m) (Fin n) R) (x : Fin n → R) :
    A.HasStrictVariationDiminishingAt (-x) ↔ A.HasStrictVariationDiminishingAt x :=
  ⟨fun h ↦ by simpa using hasStrictVariationDiminishingAt_neg h,
    hasStrictVariationDiminishingAt_neg⟩

private lemma hasWeakVariationDiminishingAt_neg {A : Matrix (Fin m) (Fin n) R} {x : Fin n → R}
    (h : A.HasWeakVariationDiminishingAt x) : A.HasWeakVariationDiminishingAt (-x) := by
  rw [hasWeakVariationDiminishingAt_def, mulVec_neg, weakSignChanges_neg, weakSignChanges_neg]
  refine ⟨h.1, fun heq hne ↦ ?_⟩
  obtain ⟨hf, hl⟩ := h.2 heq fun h0 ↦ hne (by simp [h0])
  simp [firstNonzeroSign_neg, lastNonzeroSign_neg, hf, hl]

/-- Negation preserves `Matrix.HasWeakVariationDiminishingAt`. -/
theorem hasWeakVariationDiminishingAt_neg_iff (A : Matrix (Fin m) (Fin n) R) (x : Fin n → R) :
    A.HasWeakVariationDiminishingAt (-x) ↔ A.HasWeakVariationDiminishingAt x :=
  ⟨fun h ↦ by simpa using hasWeakVariationDiminishingAt_neg h,
    hasWeakVariationDiminishingAt_neg⟩

end RingVD

section CommRingVD

variable {m n : ℕ} {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Nonzero scalar multiplication preserves `Matrix.HasStrictVariationDiminishingAt`. -/
theorem HasStrictVariationDiminishingAt.smul_of_ne_zero {A : Matrix (Fin m) (Fin n) R}
    {x : Fin n → R} (h : A.HasStrictVariationDiminishingAt x) {c : R} (hc : c ≠ 0) :
    A.HasStrictVariationDiminishingAt (c • x) := by
  rw [hasStrictVariationDiminishingAt_def, mulVec_smul, strongSignChanges_smul_of_ne_zero hc,
    weakSignChanges_smul_of_ne_zero hc]
  refine ⟨h.1, fun heq hne ↦ ?_⟩
  obtain ⟨hf, hl⟩ := h.2 heq fun h0 ↦ hne (by simp [h0])
  simp [firstStrongSign_smul, lastStrongSign_smul, firstNonzeroSign_smul, lastNonzeroSign_smul,
    hf, hl]

/-- Nonzero scalar multiplication preserves `Matrix.HasWeakVariationDiminishingAt`. -/
theorem HasWeakVariationDiminishingAt.smul_of_ne_zero {A : Matrix (Fin m) (Fin n) R}
    {x : Fin n → R} (h : A.HasWeakVariationDiminishingAt x) {c : R} (hc : c ≠ 0) :
    A.HasWeakVariationDiminishingAt (c • x) := by
  rw [hasWeakVariationDiminishingAt_def, mulVec_smul, weakSignChanges_smul_of_ne_zero hc,
    weakSignChanges_smul_of_ne_zero hc]
  refine ⟨h.1, fun heq hne ↦ ?_⟩
  obtain ⟨hf, hl⟩ := h.2 heq fun h0 ↦ hne (by simp [h0])
  simp [firstNonzeroSign_smul, lastNonzeroSign_smul, hf, hl]

end CommRingVD

end VariationDiminishingDefs

/-! ### 4. Column aggregation and order-bounded variation diminishing (`TP_r` and `TN_r`) -/

section OrderBoundedVD

private lemma det_colSum_eq_sum_pi {p n : ℕ} (w : Fin p → Fin n → ℝ)
    (M : Matrix (Fin p) (Fin n) ℝ) :
    (Matrix.of fun a b : Fin p ↦ ∑ j : Fin n, w b j * M a j).det =
      ∑ f : Fin p → Fin n, (∏ b : Fin p, w b (f b)) * (M.submatrix id f).det := by
  rw [Matrix.det_apply]
  have h1 : ∀ σ : Equiv.Perm (Fin p),
      Equiv.Perm.sign σ • ∏ b : Fin p, (Matrix.of fun a b : Fin p ↦
          ∑ j : Fin n, w b j * M a j) (σ b) b =
        ∑ f : Fin p → Fin n,
          (∏ b : Fin p, w b (f b)) * (Equiv.Perm.sign σ • ∏ b : Fin p, M (σ b) (f b)) := fun σ ↦ by
    simp only [Matrix.of_apply]; rw [Fintype.prod_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.prod_mul_distrib, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]; ring
  rw [Finset.sum_congr rfl fun σ _ ↦ h1 σ, Finset.sum_comm]
  exact Finset.sum_congr rfl fun f _ ↦ by rw [← Finset.mul_sum, Matrix.det_apply]; rfl

/-- **Column aggregation along sign blocks**: if `x ≠ 0` and `A : Matrix (Fin m) (Fin n) ℝ` is
totally positive of order `weakSignChanges x + 1`, then aggregating the columns of `A` along the
sign blocks of `x` produces a totally positive `m × (weakSignChanges x + 1)` matrix `B` satisfying
`A *ᵥ x = (firstNonzeroSign x : ℝ) • (B *ᵥ altVec (weakSignChanges x + 1))`. -/
theorem exists_mulVec_eq_isTotallyPositive_altVec {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {x : Fin n → ℝ} (hx : x ≠ 0) (hA : A.IsTotallyPositiveOfOrder (weakSignChanges x + 1)) :
    ∃ B : Matrix (Fin m) (Fin (weakSignChanges x + 1)) ℝ,
      B.IsTotallyPositive ∧
      A *ᵥ x = (firstNonzeroSign x : ℝ) • (B *ᵥ altVec (weakSignChanges x + 1)) := by
  classical
  let k := weakSignChanges x
  obtain ⟨σ, s, hσ, hs_mono, hs0, hslast, hs_sign, hs_nz⟩ := exists_signBlockPartition hx
  let S : Fin (k + 1) → Finset (Fin n) := fun b ↦
    Finset.univ.filter fun j : Fin n ↦ s b.castSucc ≤ j.val ∧ j.val < s b.succ ∧ x j ≠ 0
  have hne : ∀ b : Fin (k + 1), (S b).Nonempty := fun b ↦ by
    obtain ⟨j, hj1, hj2, hjnz⟩ := hs_nz b
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1, hj2, hjnz⟩⟩
  have hord : ∀ b₁ b₂ : Fin (k + 1), b₁ < b₂ → ∀ j₁ ∈ S b₁, ∀ j₂ ∈ S b₂, j₁ < j₂ := by
    intro b₁ b₂ hb j₁ hj₁ j₂ hj₂
    have h1 := (Finset.mem_filter.mp hj₁).2.2.1
    have h2 := (Finset.mem_filter.mp hj₂).2.1
    have hs_le : s b₁.succ ≤ s b₂.castSucc :=
      hs_mono.monotone (show b₁.val + 1 ≤ b₂.val from hb)
    change j₁.val < j₂.val; omega
  have hpos : ∀ (b : Fin (k + 1)) (j : Fin n), j ∈ S b → 0 < (σ : ℝ) * (-1 : ℝ) ^ b.val * x j :=
    fun b j hj ↦ by
      obtain ⟨_, hj1, hj2, hjnz⟩ := Finset.mem_filter.mp hj
      exact lt_of_le_of_ne (hs_sign b j hj1 hj2)
        (mul_ne_zero (mul_ne_zero (by exact_mod_cast Units.ne_zero σ)
          (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) hjnz).symm
  have hcov : ∀ j : Fin n, x j ≠ 0 → ∃ b : Fin (k + 1), j ∈ S b := by
    intro j hj
    let blkSet : Finset (Fin (k + 1)) :=
      Finset.univ.filter fun b : Fin (k + 1) ↦ s b.castSucc ≤ j.val
    have hblk_ne : blkSet.Nonempty :=
      ⟨0, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [Fin.castSucc_zero, hs0]; exact Nat.zero_le _⟩⟩
    let b₀ : Fin (k + 1) := blkSet.max' hblk_ne
    have hle : s b₀.castSucc ≤ j.val :=
      (Finset.mem_filter.mp (Finset.max'_mem blkSet hblk_ne)).2
    have hlt : j.val < s b₀.succ := by
      by_contra hge; push Not at hge
      by_cases hlast : b₀ = Fin.last k
      · have h1 : s b₀.succ = n := by rw [hlast]; simpa [Fin.succ_last] using hslast
        have hj2 := j.isLt; omega
      · have hb_lt : b₀.val < k := lt_of_le_of_ne (Fin.is_le b₀) (fun h ↦ hlast (Fin.ext h))
        let b' : Fin (k + 1) := ⟨b₀.val + 1, by omega⟩
        have hb'_le : b' ≤ b₀ := Finset.le_max' blkSet b'
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
        change b₀.val + 1 ≤ b₀.val at hb'_le; omega
    exact ⟨b₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle, hlt, hj⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (k + 1))) S := fun t₁ _ t₂ _ hne ↦
    Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ (lt_or_gt_of_ne hne).elim
      (fun hlt ↦ lt_irrefl j (hord t₁ t₂ hlt j hj₁ j hj₂))
      (fun hgt ↦ lt_irrefl j (hord t₂ t₁ hgt j hj₂ j hj₁))
  have hσ_coe : (firstNonzeroSign x : ℝ) = (σ : ℝ) := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> rw [← hσ] <;> simp
  have hσ_sq : (σ : ℝ) * (σ : ℝ) = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> norm_num
  let B : Matrix (Fin m) (Fin (k + 1)) ℝ := Matrix.of fun i t ↦ ∑ j ∈ S t, |x j| * A i j
  refine ⟨B, ?_, ?_⟩
  · intro p rows cols hrows hcols
    have hp_le : p ≤ k + 1 := by
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective cols hcols.injective
    let w : Fin p → Fin n → ℝ := fun b j ↦ if j ∈ S (cols b) then |x j| else 0
    have hsub : B.submatrix rows cols =
        Matrix.of fun a b : Fin p ↦ ∑ j : Fin n, w b j * (A.submatrix rows id) a j := by
      ext a b; simp only [B, submatrix_apply, Matrix.of_apply, id_eq, w, ite_mul, zero_mul,
        Finset.sum_ite_mem, Finset.univ_inter]
    rw [hsub, det_colSum_eq_sum_pi]
    let f₀ : Fin p → Fin n := fun b ↦ (S (cols b)).min' (hne (cols b))
    have hf₀_mem : ∀ b : Fin p, f₀ b ∈ S (cols b) := fun b ↦ (S (cols b)).min'_mem (hne (cols b))
    refine Finset.sum_pos' (fun f _ ↦ by
        by_cases hmem : ∀ b : Fin p, f b ∈ S (cols b)
        · exact mul_nonneg (Finset.prod_nonneg fun b _ ↦ by simp [w, hmem b])
            (by rw [submatrix_submatrix]; exact (hA hp_le hrows fun a b hab ↦
              hord _ _ (hcols hab) _ (hmem a) _ (hmem b)).le)
        · push Not at hmem; obtain ⟨b₀, hb₀⟩ := hmem
          rw [Finset.prod_eq_zero (Finset.mem_univ b₀) (by simp [w, hb₀]), zero_mul])
      ⟨f₀, Finset.mem_univ f₀, mul_pos (Finset.prod_pos fun b _ ↦ by
          simp only [w, hf₀_mem b, ↓reduceIte, abs_pos]
          exact (Finset.mem_filter.mp (hf₀_mem b)).2.2.2)
        (by rw [submatrix_submatrix]; exact hA hp_le hrows fun a b hab ↦
          hord _ _ (hcols hab) _ (hf₀_mem a) _ (hf₀_mem b))⟩
  · ext i
    rw [hσ_coe]
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, B, Matrix.of_apply,
      altVec_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j hj ↦ by
        have habs : |x j| = (σ : ℝ) * (-1 : ℝ) ^ t.val * x j := by
          rw [← abs_of_pos (hpos t j hj), abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
            mul_one, show |(σ : ℝ)| = 1 by rcases Int.units_eq_one_or σ with rfl | rfl <;> norm_num,
            one_mul]
        rw [habs, show (σ : ℝ) * ((σ : ℝ) * (-1 : ℝ) ^ t.val * x j * A i j * (-1 : ℝ) ^ t.val) =
          ((σ : ℝ) * (σ : ℝ)) * ((-1 : ℝ) ^ t.val * (-1 : ℝ) ^ t.val) * (A i j * x j) by ring,
          hσ_sq, neg_one_pow_mul_self_ring, one_mul, one_mul],
      ← Finset.sum_biUnion hdisj]
    exact (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
      have hx0 : x j = 0 := by_contra fun hxj ↦ let ⟨t, ht⟩ := hcov j hxj
        hj (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, ht⟩)
      rw [hx0, mul_zero]).symm

/-- **Order-bounded strict variation diminishing property**: if `A : Matrix (Fin m) (Fin n) ℝ` is
totally positive of order `r` and `x ≠ 0` satisfies `weakSignChanges x < r`, then `A` satisfies
the strict variation diminishing property at `x`. -/
theorem IsTotallyPositiveOfOrder.hasStrictVariationDiminishingAt_of_weakSignChanges_lt
    {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsTotallyPositiveOfOrder r)
    {x : Fin n → ℝ} (hx : x ≠ 0) (hlt : weakSignChanges x < r) :
    A.HasStrictVariationDiminishingAt x := by
  have hr : 1 ≤ r := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
  have hvar : weakSignChanges x ≤ r - 1 := Nat.le_pred_of_lt hlt
  exact ⟨hA.strongSignChanges_mulVec_le hr hx hvar, fun heq hne ↦
    ⟨hA.firstStrongSign_mulVec_eq_of_eq hr hne hvar heq,
      hA.lastStrongSign_mulVec_eq_of_eq hr hne hvar heq⟩⟩

/-- **Order-bounded weak variation diminishing property**: if `A : Matrix (Fin m) (Fin n) ℝ` is
totally nonnegative of order `r` and `weakSignChanges x < r`, then `A` satisfies the weak variation
diminishing property at `x`. -/
theorem IsTotallyNonnegOfOrder.hasWeakVariationDiminishingAt_of_weakSignChanges_lt
    {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsTotallyNonnegOfOrder r)
    {x : Fin n → ℝ} (hlt : weakSignChanges x < r) :
    A.HasWeakVariationDiminishingAt x := by
  have hr : 1 ≤ r := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
  have hvar : weakSignChanges x ≤ r - 1 := Nat.le_pred_of_lt hlt
  exact ⟨hA.weakSignChanges_mulVec_le hr hvar, fun heq hne ↦
    ⟨hA.firstNonzeroSign_mulVec_eq_of_eq hr hne hvar heq,
      hA.lastNonzeroSign_mulVec_eq_of_eq hr hne hvar heq⟩⟩

end OrderBoundedVD

/-! ### 5. Converse criteria and full variation-diminishing characterizations -/

section Characterizations

/-- **Single-vector contiguous converse criterion for `TP_k`**: if every contiguous `r × r`
submatrix `B` (`1 ≤ r ≤ k`) of `A` satisfies strict variation diminution at its zeroth adjugate
column `B.adjugate *ᵥ e₀` whenever that vector is nonzero, then `A` is totally positive of order
`k`. -/
theorem isTotallyPositiveOfOrder_of_contiguous_adjugate_strictVD {m n : ℕ} (k : ℕ)
    {A : Matrix (Fin m) (Fin n) ℝ}
    (h : ∀ ⦃r : ℕ⦄ (hr : 1 ≤ r), r ≤ k → ∀ ⦃i₀ j₀ : ℕ⦄ (hi : i₀ + r ≤ m) (hj : j₀ + r ≤ n),
      let B := A.contiguousSubmatrix r hi hj
      let v : Fin r → ℝ := B.adjugate *ᵥ Pi.single ⟨0, hr⟩ 1
      v ≠ 0 → B.HasStrictVariationDiminishingAt v) :
    A.IsTotallyPositiveOfOrder k := by
  rw [isTotallyPositiveOfOrder_iff_hasPosContiguousMinorsOfOrder]
  have hrec : ∀ t : ℕ, t ≤ k → A.HasPosContiguousMinorsOfOrder t := fun t ↦ by
    induction t with
    | zero =>
      intro _ j hj _ _ _ _; have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0; simp [det_isEmpty]
    | succ s ih =>
      intro hsk j hjs i₀ j₀ hi hj
      rcases lt_or_eq_of_le hjs with hlt | rfl
      · exact ih (Nat.le_of_succ_le hsk) (Nat.lt_succ_iff.mp hlt) hi hj
      · have hTPs := (isTotallyPositiveOfOrder_iff_hasPosContiguousMinorsOfOrder s A).mpr
          (ih (Nat.le_of_succ_le hsk))
        let B := A.contiguousSubmatrix (s + 1) hi hj
        have hB_TPs : B.IsTotallyPositiveOfOrder s := by
          dsimp only [B]; rw [contiguousSubmatrix_def]
          exact hTPs.submatrix (fun a b hab ↦ by change i₀ + a.val < i₀ + b.val; omega)
            (fun a b hab ↦ by change j₀ + a.val < j₀ + b.val; omega)
        let v : Fin (s + 1) → ℝ := B.adjugate *ᵥ Pi.single 0 1
        have hv_mem : v ∈ altSignOrthant (s + 1) := adjugate_col_zero_mem_altSignOrthant
          (Nat.succ_pos s) (fun r c hr hc ↦ hB_TPs le_rfl hr hc)
        have hv0_pos : 0 < v 0 := adjugate_col_zero_apply_zero_pos (Nat.succ_pos s)
          (fun r c hr hc ↦ hB_TPs le_rfl hr hc)
        have hv_sc : weakSignChanges v = s := by
          simpa using weakSignChanges_eq_sub_one_of_isAlternatingVec ((isAlternatingVec_iff v).mpr
            ((mem_altSignOrthant_iff).mp hv_mem))
        have hBv : B *ᵥ v = B.det • Pi.single 0 1 := by
          rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
        have hVD : B.HasStrictVariationDiminishingAt v :=
          h (Nat.succ_pos s) hsk hi hj (mem_altSignOrthant_ne_zero hv_mem)
        have hdet_ne : B.det ≠ 0 := fun h0 ↦ by
          have hle : strongSignChanges (B *ᵥ v) ≤ weakSignChanges v := hVD.1
          rw [hBv, h0, zero_smul, strongSignChanges_zero, hv_sc] at hle; omega
        have hBv_max : strongSignChanges (B *ᵥ v) = s := by
          rw [hBv, strongSignChanges_smul_of_ne_zero hdet_ne, strongSignChanges_single]; simp
        have hfirst : firstStrongSign (B *ᵥ v) = firstNonzeroSign v :=
          (hVD.2 (hBv_max.trans hv_sc.symm) fun h0 ↦ by
            have := congrFun h0 0; rw [hBv] at this; simp [hdet_ne] at this).1
        have hsing0 : (Pi.single 0 (1 : ℝ) : Fin (s + 1) → ℝ) ⟨0, Nat.succ_pos s⟩ = 1 := by
          simp [show (⟨0, Nat.succ_pos s⟩ : Fin (s + 1)) = 0 from rfl]
        have hv0_pos' : 0 < v ⟨0, Nat.succ_pos s⟩ := hv0_pos
        rw [hBv, firstStrongSign_smul, firstStrongSign_eq_sign_zero_of_ne_zero (Nat.succ_pos s)
            (by rw [hsing0]; exact one_ne_zero),
          hsing0, sign_one, mul_one,
          firstNonzeroSign_eq_sign_zero_of_ne_zero (Nat.succ_pos s) hv0_pos'.ne',
          sign_pos hv0_pos'] at hfirst
        exact sign_eq_one_iff.mp hfirst
  exact hrec k le_rfl

/-- **Order-bounded variation-diminishing characterization of `TP_k`**: a real `m × n` matrix `A`
is totally positive of order `k` if and only if `A` satisfies the strict variation diminishing
property at every nonzero `x : Fin n → ℝ` with `weakSignChanges x < k`. -/
theorem isTotallyPositiveOfOrder_iff_variationDiminishing {m n : ℕ} (k : ℕ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    A.IsTotallyPositiveOfOrder k ↔
      ∀ x : Fin n → ℝ, x ≠ 0 → weakSignChanges x < k → A.HasStrictVariationDiminishingAt x := by
  refine ⟨fun hA _ hx hlt ↦ hA.hasStrictVariationDiminishingAt_of_weakSignChanges_lt hx hlt,
    fun h ↦ isTotallyPositiveOfOrder_of_contiguous_adjugate_strictVD k
      fun r hr hrk i₀ j₀ hi hj hv_ne ↦ ?_⟩
  let rows : Fin r → Fin m := fun a ↦ ⟨i₀ + a.val, by omega⟩
  let cols : Fin r → Fin n := fun b ↦ ⟨j₀ + b.val, by omega⟩
  have hrows : StrictMono rows := fun a b hab ↦ by change i₀ + a.val < i₀ + b.val; omega
  have hcols : StrictMono cols := fun a b hab ↦ by change j₀ + a.val < j₀ + b.val; omega
  let v : Fin r → ℝ := (A.contiguousSubmatrix r hi hj).adjugate *ᵥ Pi.single ⟨0, hr⟩ 1
  exact (h (extendZero cols v) (fun h0 ↦ hv_ne ((extendZero_eq_zero_iff hcols.injective v).mp h0))
    (by rw [weakSignChanges_extendZero hcols v]
        have := weakSignChanges_le_sub_one v; omega)).submatrix hrows hcols

/-- **Variation-diminishing characterization of total positivity** (Brown–Johnstone–MacGibbon /
Gantmacher–Krein): a real `m × n` matrix `A` is totally positive if and only if it satisfies the
strict variation diminishing property at every nonzero vector `x : Fin n → ℝ`. -/
theorem isTotallyPositive_iff_variationDiminishing {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    A.IsTotallyPositive ↔ ∀ x : Fin n → ℝ, x ≠ 0 → A.HasStrictVariationDiminishingAt x := by
  rw [isTotallyPositive_iff_ofOrder A (show min m n ≤ n + 1 by omega),
    isTotallyPositiveOfOrder_iff_variationDiminishing]
  exact ⟨fun h x hx ↦ h x hx (by have := weakSignChanges_le_sub_one x; omega),
    fun h x hx _ ↦ h x hx⟩

private lemma alternating_sign_decomp {s : ℕ} {α : Fin (s + 1) → ℝ} (hα : IsAlternatingVec α) :
    ∀ j : Fin (s + 1), α j = (-1 : ℝ) ^ j.val * (SignType.sign (α 0) : ℝ) * |α j| := by
  have hind : ∀ (m : ℕ) (hm : m < s + 1),
      α ⟨m, hm⟩ = (-1 : ℝ) ^ m * (SignType.sign (α 0) : ℝ) * |α ⟨m, hm⟩| := fun m ↦ by
    induction m with
    | zero =>
      intro _; change α 0 = (-1 : ℝ) ^ 0 * (SignType.sign (α 0) : ℝ) * |α 0|
      rcases lt_or_gt_of_ne (hα.1 0) with h | h
      · rw [pow_zero, one_mul, sign_neg h, SignType.coe_neg_one, abs_of_neg h]; ring
      · rw [pow_zero, one_mul, sign_pos h, SignType.coe_one, abs_of_pos h]; ring
    | succ m ih =>
      intro hm; have ih' := ih (by omega)
      have hneg_prod := hα.2 ⟨m, by omega⟩ ⟨m + 1, hm⟩ rfl
      have hne_m : 0 < |α ⟨m, by omega⟩| := abs_pos.mpr (hα.1 ⟨m, by omega⟩)
      have hpow_or : (-1 : ℝ) ^ m = 1 ∨ (-1 : ℝ) ^ m = -1 := by
        rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
        · left; rw [ht, ← two_mul, pow_mul, neg_one_sq, one_pow]
        · right; rw [ht, pow_add, pow_one, pow_mul, neg_one_sq, one_pow, one_mul]
      have hs_or : (SignType.sign (α 0) : ℝ) = 1 ∨ (SignType.sign (α 0) : ℝ) = -1 := by
        rcases lt_or_gt_of_ne (hα.1 0) with h | h
        · right; rw [sign_neg h, SignType.coe_neg_one]
        · left; rw [sign_pos h, SignType.coe_one]
      rcases hpow_or with hp | hp <;> rcases hs_or with hs | hs
      · have : 0 < α ⟨m, by omega⟩ := by rw [ih', hp, hs]; linarith
        rw [pow_succ, hp, hs, abs_of_neg (by nlinarith : α ⟨m + 1, hm⟩ < 0)]; ring
      · have : α ⟨m, by omega⟩ < 0 := by rw [ih', hp, hs]; linarith
        rw [pow_succ, hp, hs, abs_of_pos (by nlinarith : 0 < α ⟨m + 1, hm⟩)]; ring
      · have : α ⟨m, by omega⟩ < 0 := by rw [ih', hp, hs]; linarith
        rw [pow_succ, hp, hs, abs_of_pos (by nlinarith : 0 < α ⟨m + 1, hm⟩)]; ring
      · have : 0 < α ⟨m, by omega⟩ := by rw [ih', hp, hs]; linarith
        rw [pow_succ, hp, hs, abs_of_neg (by nlinarith : α ⟨m + 1, hm⟩ < 0)]; ring
  intro j; exact hind j.val j.isLt

/-- **Single-vector submatrix converse criterion for `TN_k`**: if every `r × r` submatrix `B`
(`1 ≤ r ≤ k`) of `A` satisfies weak variation diminution at `B.adjugate *ᵥ α` for some strictly
alternating vector `α : Fin r → ℝ`, then `A` is totally nonnegative of order `k`. -/
theorem isTotallyNonnegOfOrder_of_submatrix_adjugate_weakVD {m n : ℕ} (k : ℕ)
    {A : Matrix (Fin m) (Fin n) ℝ}
    (h : ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ k → ∀ ⦃rows : Fin r → Fin m⦄ ⦃cols : Fin r → Fin n⦄,
      StrictMono rows → StrictMono cols →
      ∃ α : Fin r → ℝ, IsAlternatingVec α ∧
        (A.submatrix rows cols).HasWeakVariationDiminishingAt
          ((A.submatrix rows cols).adjugate *ᵥ α)) :
    A.IsTotallyNonnegOfOrder k := by
  have hrec : ∀ t : ℕ, t ≤ k → A.IsTotallyNonnegOfOrder t := fun t ↦ by
    induction t with
    | zero =>
      intro _ j hj _ _ _ _; have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0; simp [det_isEmpty]
    | succ s ih =>
      intro hsk j hjs rows cols hrows hcols
      rcases lt_or_eq_of_le hjs with hlt | rfl
      · exact ih (Nat.le_of_succ_le hsk) (Nat.lt_succ_iff.mp hlt) hrows hcols
      · let B : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ := A.submatrix rows cols
        have hB_t := (ih (Nat.le_of_succ_le hsk)).submatrix hrows hcols
        by_contra hneg; push Not at hneg
        obtain ⟨α, hα, hVD⟩ := h (Nat.succ_pos s) hsk hrows hcols
        let η : SignType := SignType.sign (α 0)
        have hη_ne : η ≠ 0 := sign_ne_zero.mpr (hα.1 0)
        have hη_coe_sq : (η : ℝ) * (η : ℝ) = 1 := by
          cases hη : η with
          | zero => exact absurd hη hη_ne
          | pos => simp
          | neg => simp
        let S (i : Fin (s + 1)) : ℝ :=
          ∑ j : Fin (s + 1), |α j| * (B.submatrix j.succAbove i.succAbove).det
        have hnn (i j : Fin (s + 1)) : 0 ≤ |α j| * (B.submatrix j.succAbove i.succAbove).det :=
          mul_nonneg (abs_nonneg _)
            (hB_t le_rfl (Fin.strictMono_succAbove j) (Fin.strictMono_succAbove i))
        have hS_pos (i : Fin (s + 1)) : 0 < S i :=
          lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ hnn i j) fun hS0 ↦ by
            have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn i j).mp hS0.symm
            have hrow0 (j : Fin (s + 1)) : B.adjugate i j = 0 := by
              rw [adjugate_fin_succ_eq_det_submatrix, (mul_eq_zero.mp (hall0 j
                (Finset.mem_univ j))).resolve_left (abs_ne_zero.mpr (hα.1 j)), mul_zero]
            rw [← show (B.adjugate * B) i i = B.det by
              rw [adjugate_mul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one],
              Matrix.mul_apply] at hneg
            exact hneg.ne (Finset.sum_eq_zero fun j _ ↦ by rw [hrow0 j, zero_mul])
        let z : Fin (s + 1) → ℝ := B.adjugate *ᵥ α
        have hz_eq : z = fun i ↦ (-1 : ℝ) ^ i.val * (η : ℝ) * S i := by
          ext i; simp only [z, mulVec, dotProduct, S, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          conv_lhs => rw [adjugate_fin_succ_eq_det_submatrix, alternating_sign_decomp hα j,
            add_comm j.val i.val, pow_add]
          rw [show (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ j.val *
                (B.submatrix j.succAbove i.succAbove).det *
                ((-1 : ℝ) ^ j.val * (η : ℝ) * |α j|) =
                ((-1 : ℝ) ^ j.val * (-1 : ℝ) ^ j.val) *
                ((-1 : ℝ) ^ i.val * (η : ℝ) *
                  (|α j| * (B.submatrix j.succAbove i.succAbove).det)) by ring,
            neg_one_pow_mul_self_ring, one_mul]
        have hz_alt : IsAlternatingVec z := ⟨fun i ↦ by
            rw [hz_eq]
            refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_)
              (hS_pos i).ne'
            cases hη : η with
            | zero => exact absurd hη hη_ne
            | pos => simp
            | neg => simp,
          fun a b hab ↦ by
            rw [hz_eq,
              show ((-1 : ℝ) ^ a.val * (η : ℝ) * S a) * ((-1 : ℝ) ^ b.val * (η : ℝ) * S b) =
                ((-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val) * ((η : ℝ) * (η : ℝ)) * (S a * S b) by ring,
              show (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val = -1 by
                rw [← hab, pow_add, pow_one, ← mul_assoc, neg_one_pow_mul_self_ring, one_mul],
              hη_coe_sq, mul_one, neg_one_mul]
            exact neg_lt_zero.mpr (mul_pos (hS_pos a) (hS_pos b))⟩
        have hBz : B *ᵥ z = B.det • α := by
          rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
        have hfirst : firstNonzeroSign (B *ᵥ z) = firstNonzeroSign z := (hVD.2 (by
            rw [hBz, weakSignChanges_smul_of_ne_zero hneg.ne,
              weakSignChanges_eq_sub_one_of_isAlternatingVec hα,
              weakSignChanges_eq_sub_one_of_isAlternatingVec hz_alt])
          fun h0 ↦ by have := congrFun h0 0; rw [hBz] at this
                      exact mul_ne_zero hneg.ne (hα.1 0) (by simpa using this)).1
        rw [hBz, firstNonzeroSign_smul, sign_neg hneg,
          firstNonzeroSign_eq_sign_zero_of_ne_zero (Nat.succ_pos s) (hα.1 0),
          firstNonzeroSign_eq_sign_zero_of_ne_zero (Nat.succ_pos s) (hz_alt.1 0), hz_eq] at hfirst
        simp only [pow_zero, one_mul, neg_one_mul] at hfirst
        have hz0_sign : SignType.sign ((η : ℝ) * S ⟨0, Nat.succ_pos s⟩) = η := by
          cases hη : η with
          | zero => exact absurd hη hη_ne
          | neg =>
            have hcoe : (SignType.neg : ℝ) = -1 := rfl
            rw [hcoe, neg_one_mul, sign_neg (neg_lt_zero.mpr (hS_pos ⟨0, Nat.succ_pos s⟩))]; rfl
          | pos =>
            have hcoe : (SignType.pos : ℝ) = 1 := rfl
            rw [hcoe, one_mul, sign_pos (hS_pos ⟨0, Nat.succ_pos s⟩)]; rfl
        rw [hz0_sign] at hfirst
        exact hη_ne (SignType.neg_eq_self_iff.mp hfirst)
  exact hrec k le_rfl

/-- **Order-bounded variation-diminishing characterization of `TN_k`**: a real `m × n` matrix `A`
is totally nonnegative of order `k` if and only if `A` satisfies the weak variation diminishing
property at every `x : Fin n → ℝ` with `weakSignChanges x < k`. -/
theorem isTotallyNonnegOfOrder_iff_variationDiminishing {m n : ℕ} (k : ℕ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    A.IsTotallyNonnegOfOrder k ↔
      ∀ x : Fin n → ℝ, weakSignChanges x < k → A.HasWeakVariationDiminishingAt x := by
  refine ⟨fun hA _ hlt ↦ hA.hasWeakVariationDiminishingAt_of_weakSignChanges_lt hlt,
    fun h ↦ isTotallyNonnegOfOrder_of_submatrix_adjugate_weakVD k
      fun r hr hrk rows cols hrows hcols ↦ ?_⟩
  let v : Fin r → ℝ := (A.submatrix rows cols).adjugate *ᵥ altVec r
  refine ⟨altVec r, isAlternatingVec_altVec r, (h (extendZero cols v) ?_).submatrix hrows hcols⟩
  rw [weakSignChanges_extendZero hcols v]
  have := weakSignChanges_le_sub_one v; omega

/-- **Variation-diminishing characterization of total nonnegativity** (Schoenberg /
Gantmacher–Krein): a real `m × n` matrix `A` is totally nonnegative if and only if it satisfies the
weak variation diminishing property at every vector `x : Fin n → ℝ`. -/
theorem isTotallyNonnegRect_iff_variationDiminishing {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    A.IsTotallyNonnegRect ↔ ∀ x : Fin n → ℝ, A.HasWeakVariationDiminishingAt x := by
  rw [isTotallyNonnegRect_iff_ofOrder A (show min m n ≤ n + 1 by omega),
    isTotallyNonnegOfOrder_iff_variationDiminishing]
  exact ⟨fun h x ↦ h x (by have := weakSignChanges_le_sub_one x; omega), fun h x _ ↦ h x⟩

end Characterizations

/-! ### 6. Concrete `Fin 2` and `Fin 3` witnesses -/

section Witnesses

/-- Concrete `Fin 2` witness for Whitney's density theorem: the `2 × 2` identity matrix is
totally nonnegative of order `2` and has a `TP_2` approximation within entrywise distance
`< 1 / 2`. -/
theorem exists_isTotallyPositiveOfOrder_abs_sub_lt_finTwo :
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ,
      B.IsTotallyPositiveOfOrder 2 ∧
        ∀ i j, |B i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| < (1 : ℝ) / 2 :=
  exists_isTotallyPositiveOfOrder_abs_sub_lt
    ((isTotallyNonnegRect_iff_isTotallyNonneg _).mpr IsTotallyNonneg.one |>.ofOrder 2)
    (by norm_num)

/-- Concrete `Fin 2` witness for the variation-diminishing characterization of total positivity:
the symmetric `2 × 2` matrix with diagonal `2` and off-diagonal `1` is totally positive and
satisfies strict variation diminution at every nonzero vector. -/
theorem exists_isTotallyPositive_variationDiminishing_finTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsTotallyPositive ∧ ∀ x : Fin 2 → ℝ, x ≠ 0 → A.HasStrictVariationDiminishingAt x := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  have hTP : A.IsTotallyPositive := by
    rw [isTotallyPositive_iff_hasPosContiguousMinors]; intro k i₀ j₀ hi hj
    have hk : k ≤ 2 := by omega
    interval_cases k
    · simp [contiguousSubmatrix_def, det_isEmpty]
    · rw [contiguousSubmatrix_def, det_fin_one]
      have : i₀ < 2 := by omega
      have : j₀ < 2 := by omega
      interval_cases i₀ <;> interval_cases j₀ <;> norm_num [A]
    · rw [contiguousSubmatrix_def, det_fin_two]
      have hi0 : i₀ = 0 := by omega
      have hj0 : j₀ = 0 := by omega
      subst hi0; subst hj0; norm_num [A]
  exact ⟨A, hTP, (isTotallyPositive_iff_variationDiminishing A).mp hTP⟩

/-- Concrete `Fin 3` sharpness witness for order-bounded variation diminution: the integer matrix
with rows `(6, 4, 2)`, `(4, 3, 4)`, `(2, 4, 6)` is `TP_2` with negative determinant `-32`,
satisfies strict variation diminution at the non-alternating vector `![1, 1, -1]` (where
`weakSignChanges = 1 < 2`), and fails strict variation diminution at the alternating vector
`![1, -2, 1]`. -/
theorem exists_isTotallyPositiveOfOrder_two_det_neg_variationDiminishing_finThree :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A.IsTotallyPositiveOfOrder 2 ∧ A.det < 0 ∧
        A.HasStrictVariationDiminishingAt ![1, 1, -1] ∧
        ¬ A.HasStrictVariationDiminishingAt ![1, -2, 1] := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 6 | 0, 1 => 4 | 0, 2 => 2
    | 1, 0 => 4 | 1, 1 => 3 | 1, 2 => 4
    | 2, 0 => 2 | 2, 1 => 4 | _, _ => 6
  have hTP2 : A.IsTotallyPositiveOfOrder 2 := by
    rw [isTotallyPositiveOfOrder_iff_hasPosContiguousMinorsOfOrder]; intro k hk i₀ j₀ hi hj
    interval_cases k
    · simp [contiguousSubmatrix_def, det_isEmpty]
    · rw [contiguousSubmatrix_def, det_fin_one]
      have : i₀ < 3 := by omega
      have : j₀ < 3 := by omega
      interval_cases i₀ <;> interval_cases j₀ <;> norm_num [A]
    · rw [contiguousSubmatrix_def, det_fin_two]
      have : i₀ < 2 := by omega
      have : j₀ < 2 := by omega
      interval_cases i₀ <;> interval_cases j₀ <;> norm_num [A]
  have hdet : A.det < 0 := by rw [det_fin_three]; norm_num [A]
  let x : Fin 3 → ℝ := ![1, 1, -1]
  have hx_ne : x ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num [x] at this
  have hx_sc : weakSignChanges x < 2 := by
    by_contra hge; push Not at hge
    obtain ⟨idx, θ, hidx, halt⟩ := (le_weakSignChanges_iff_exists_strictMono hx_ne 2).mp hge
    have h01 : (idx 0).val < (idx 1).val := hidx (show (0 : Fin 3) < 1 by decide)
    have h12 : (idx 1).val < (idx 2).val := hidx (show (1 : Fin 3) < 2 by decide)
    have h2 : (idx 2).val < 3 := (idx 2).isLt
    have hp0 := halt 0; have hp1 := halt 1
    rw [show idx 0 = 0 from Fin.ext (by omega)] at hp0
    rw [show idx 1 = 1 from Fin.ext (by omega)] at hp1
    rcases Int.units_eq_one_or θ with rfl | rfl
    · norm_num [x] at hp1
    · norm_num [x] at hp0
  let z : Fin 3 → ℝ := ![1, -2, 1]
  have hnot_vd : ¬ A.HasStrictVariationDiminishingAt z := fun hvd ↦ by
    have hz_sc : weakSignChanges z = 2 := by
      simpa using weakSignChanges_eq_sub_one_of_isAlternatingVec
        ⟨fun i ↦ by fin_cases i <;> norm_num [z],
          fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [z]⟩
    have hAz : A *ᵥ z = ![0, 2, 0] := by
      ext i; fin_cases i <;> norm_num [A, z, mulVec, dotProduct, Fin.sum_univ_three]
    have hAz_ne : A *ᵥ z ≠ 0 := fun h0 ↦ by
      have := congrFun h0 1; rw [hAz] at this; norm_num at this
    have hAz_max : strongSignChanges (A *ᵥ z) = 2 := by
      have hdual := strongSignChanges_add_weakSignChanges_altSign hAz_ne
      have hmin0 : weakSignChanges (altSign (A *ᵥ z)) = 0 := by
        rw [hAz, weakSignChanges_def,
          show List.ofFn (altSign ![0, (2 : ℝ), 0]) = [0, -2, 0] from by
            simp [List.ofFn_succ, altSign_apply],
          List.signVariations_zero_cons, List.signVariations_cons_zero_cons,
          List.signVariations_singleton]
      omega
    have hfirst := (hvd.2 (hAz_max.trans hz_sc.symm) hAz_ne).1
    have hAz_first : firstStrongSign (A *ᵥ z) = -1 := by
      have hsg := sign_eq_firstStrongSign_of_strongSignChanges_eq hAz_ne hAz_max strictMono_id
        (θ := -1) (fun j ↦ by fin_cases j <;> norm_num [hAz])
      simpa using hsg.symm
    have hz_first : firstNonzeroSign z = 1 :=
      (firstNonzeroSign_eq_sign_zero_of_ne_zero (by decide) (by norm_num [z])).trans
        (sign_pos (by norm_num [z]))
    rw [hAz_first, hz_first] at hfirst
    exact absurd hfirst (by decide)
  exact ⟨A, hTP2, hdet, hTP2.hasStrictVariationDiminishingAt_of_weakSignChanges_lt hx_ne hx_sc,
    hnot_vd⟩

end Witnesses

end Matrix
