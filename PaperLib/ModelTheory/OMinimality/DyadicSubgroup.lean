/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IsRealClosed.Basic

import PaperLib.FieldTheory.IsRealClosed.RealClosure
import Mathlib.Algebra.Order.Field.Subfield
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Dyadic Subgroups of Real Closed Ordered Fields

Formalizes the algebraic theory of discrete dyadic multiplicative subgroups `A ⊆ R^{>0}` of real
closed ordered fields `R` underlying van den Dries's (1985) model-completeness and decidability
theorem for `(ℝ, 0, 1, +, -, ·, ≤, 2^ℤ)`:

1. **Discrete dyadic subgroups and floor function (`IsDyadicSubgroup`, `dyadicFloor`)**:
   uniqueness of the dyadic floor `a ≤ x < 2 * a`, classification of elements of `A` in finite
   intervals `[2^z₁, 2^z₂]` as integer powers of `2`, and floor-closed subfields
   (`IsDyadicClosedSubfield`).
2. **Positive `n`-th roots and Euclidean division (`existsUnique_pos_pow_eq_of_isRealClosed`,
   `IsDyadicSubgroup.exists_eq_two_pow_mul_pow`)**: every `a ∈ A` decomposes as `2^r * b^n` with
   `r < n` and `b ∈ A`, and `2^z = b^n` forces `(n : ℤ) ∣ z`.
3. **Algebraic floor persistence and real-closure lifting
   (`IsDyadicSubgroup.exists_pow_dyadicFloor_mem_of_isAlgebraic`,
   `IsDyadicSubgroup.lift_algebraicClosure_preserves_dyadic`)**: Newton-polygon pigeonhole bound
   showing `(dyadicFloor R A y)^r ∈ F ∩ A` for `y > 0` algebraic over a dyadic-closed subfield `F`,
   purity of `E ∩ A` for real closed `E`, and canonical prime realization on `ℝ` and
   `algebraicClosure ℚ R`.

## Main definitions

- `PaperLib.ModelTheory.OMinimality.IsDyadicSubgroup`: predicate asserting that `A ⊆ R` is a
  multiplicative subgroup of `R^{>0}` with least element above `1` equal to `2` and dyadic floor
  intervals `[a, 2 * a)` covering `R^{>0}`.
- `PaperLib.ModelTheory.OMinimality.dyadicFloor`: canonical floor map `λ_{R, A} : R → R` selecting
  the unique `a ∈ A` with `a ≤ x < 2 * a` for `x > 0`, and `0` otherwise.
- `PaperLib.ModelTheory.OMinimality.IsDyadicClosedSubfield`: predicate on `F : Subfield R`
  asserting closure of `F^{>0}` under `dyadicFloor R A` (`isDyadicClosedSubfield_top`).

## Main results

- `PaperLib.ModelTheory.OMinimality.IsDyadicSubgroup.floor_unique`,
  `PaperLib.ModelTheory.OMinimality.IsDyadicSubgroup.eq_two_zpow_of_zpow_le_zpow`: uniqueness of
  dyadic floors and finiteness of standard-scale intervals in `A`.
- `PaperLib.ModelTheory.OMinimality.existsUnique_pos_pow_eq_of_isRealClosed`,
  `PaperLib.ModelTheory.OMinimality.IsDyadicSubgroup.exists_eq_two_pow_mul_pow`,
  `PaperLib.ModelTheory.OMinimality.IsDyadicSubgroup.dvd_of_two_zpow_eq_pow`: positive `n`-th roots
  in real closed fields and `ℤ`-group Euclidean division in `A`.
- `PaperLib.ModelTheory.OMinimality.IsDyadicSubgroup.exists_pow_dyadicFloor_mem_of_isAlgebraic`,
  `PaperLib.ModelTheory.OMinimality.IsDyadicSubgroup.isDyadicClosedSubfield_algebraicClosure`,
  `PaperLib.ModelTheory.OMinimality.IsDyadicSubgroup.lift_algebraicClosure_preserves_dyadic`:
  algebraic floor persistence and Artin–Schreier real-closure lifting.
- `PaperLib.ModelTheory.OMinimality.isDyadicSubgroup_realPow2Set`,
  `PaperLib.ModelTheory.OMinimality.IsDyadicSubgroup.preimage_algebraicClosure_rat`: realization of
  `2^ℤ` on `ℝ` and characterization of `A ∩ algebraicClosure ℚ R = 2^ℤ`.

## References

- Lou van den Dries, "The field of reals with a predicate for the powers of two",
  *Manuscripta Mathematica* **54** (1985), 187–195 (DOI: 10.1007/BF01171706).

## Tags

o-minimality, real closed fields, powers of two, dyadic subgroup, valuation subgroup
-/

public section

namespace PaperLib.ModelTheory.OMinimality

open IntermediateField Polynomial

/-! ### 1. Discrete Dyadic Subgroups, Dyadic Floor, and Finite Intervals -/

/-- A subset `A ⊆ R` of an ordered field `R` is a *discrete dyadic subgroup* if `A` is a
multiplicative subgroup of `R^{>0}` containing `2` as its least element strictly greater than `1`
such that the half-open intervals `[a, 2 * a)` (`a ∈ A`) cover `R^{>0}`. -/
structure IsDyadicSubgroup (R : Type*) [Field R] [LinearOrder R] (A : Set R) : Prop where
  /-- `1` belongs to `A`. -/
  one_mem : (1 : R) ∈ A
  /-- Every element of `A` is strictly positive. -/
  pos : ∀ ⦃a : R⦄, a ∈ A → 0 < a
  /-- `A` is closed under multiplication. -/
  mul_mem : ∀ ⦃a b : R⦄, a ∈ A → b ∈ A → a * b ∈ A
  /-- `A` is closed under multiplicative inversion. -/
  inv_mem : ∀ ⦃a : R⦄, a ∈ A → a⁻¹ ∈ A
  /-- `2` belongs to `A`. -/
  two_mem : (2 : R) ∈ A
  /-- No element of `A` lies strictly between `1` and `2`. -/
  two_le_of_one_lt : ∀ ⦃a : R⦄, a ∈ A → 1 < a → (2 : R) ≤ a
  /-- Every positive element of `R` lies in `[a, 2 * a)` for some `a ∈ A`. -/
  exists_floor : ∀ ⦃x : R⦄, 0 < x → ∃ a ∈ A, a ≤ x ∧ x < 2 * a

/-- Characterization of `IsDyadicSubgroup` as a conjunction of its seven defining axioms. -/
theorem isDyadicSubgroup_iff {R : Type*} [Field R] [LinearOrder R] {A : Set R} :
    IsDyadicSubgroup R A ↔
      (1 : R) ∈ A ∧ (∀ ⦃a : R⦄, a ∈ A → 0 < a) ∧
      (∀ ⦃a b : R⦄, a ∈ A → b ∈ A → a * b ∈ A) ∧
      (∀ ⦃a : R⦄, a ∈ A → a⁻¹ ∈ A) ∧ (2 : R) ∈ A ∧
      (∀ ⦃a : R⦄, a ∈ A → 1 < a → (2 : R) ≤ a) ∧
      (∀ ⦃x : R⦄, 0 < x → ∃ a ∈ A, a ≤ x ∧ x < 2 * a) :=
  ⟨fun h ↦ ⟨h.one_mem, h.pos, h.mul_mem, h.inv_mem, h.two_mem, h.two_le_of_one_lt, h.exists_floor⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- Canonical dyadic floor map `λ_{R, A} : R → R`, choosing `a ∈ A` with `a ≤ x < 2 * a` when one
exists and returning `0` otherwise. -/
noncomputable def dyadicFloor (R : Type*) [Field R] [LinearOrder R] (A : Set R) (x : R) : R :=
  let _ := Classical.propDecidable (∃ a ∈ A, a ≤ x ∧ x < 2 * a)
  if h : ∃ a ∈ A, a ≤ x ∧ x < 2 * a then Classical.choose h else 0

/-- A subfield `F ⊆ R` is *dyadic-closed* with respect to `A` if `dyadicFloor R A x ∈ F` for every
positive `x ∈ F`. -/
def IsDyadicClosedSubfield (R : Type*) [Field R] [LinearOrder R] (A : Set R)
    (F : Subfield R) : Prop :=
  ∀ ⦃x : R⦄, x ∈ F → 0 < x → dyadicFloor R A x ∈ F

/-- Unfolding characterization of `IsDyadicClosedSubfield`. -/
theorem isDyadicClosedSubfield_iff {R : Type*} [Field R] [LinearOrder R] {A : Set R}
    {F : Subfield R} :
    IsDyadicClosedSubfield R A F ↔ ∀ ⦃x : R⦄, x ∈ F → 0 < x → dyadicFloor R A x ∈ F :=
  Iff.rfl

/-- The improper subfield `⊤ : Subfield R` is dyadic-closed with respect to every `A ⊆ R`. -/
@[simp]
theorem isDyadicClosedSubfield_top (R : Type*) [Field R] [LinearOrder R] (A : Set R) :
    IsDyadicClosedSubfield R A (⊤ : Subfield R) :=
  fun _ _ _ ↦ Subfield.mem_top _

section BasicProperties

variable {R : Type*} [Field R] [LinearOrder R] {A : Set R}

/-- A discrete dyadic subgroup is closed under natural-number powers. -/
theorem IsDyadicSubgroup.pow_mem (hA : IsDyadicSubgroup R A) {a : R} (ha : a ∈ A) (n : ℕ) :
    a ^ n ∈ A := by
  induction n with
  | zero => simpa using hA.one_mem
  | succ n ih => rw [pow_succ]; exact hA.mul_mem ih ha

/-- A discrete dyadic subgroup is closed under integer powers. -/
theorem IsDyadicSubgroup.zpow_mem (hA : IsDyadicSubgroup R A) {a : R} (ha : a ∈ A) (z : ℤ) :
    a ^ z ∈ A := by
  cases z with
  | ofNat n => simpa using hA.pow_mem ha n
  | negSucc n =>
    rw [zpow_negSucc]
    exact hA.inv_mem (hA.pow_mem ha (n + 1))

/-- Every integer power `(2 : R) ^ z` belongs to a discrete dyadic subgroup `A`. -/
theorem IsDyadicSubgroup.zpow_two_mem (hA : IsDyadicSubgroup R A) (z : ℤ) :
    (2 : R) ^ z ∈ A :=
  hA.zpow_mem hA.two_mem z

/-- A discrete dyadic subgroup is closed under division. -/
theorem IsDyadicSubgroup.div_mem (hA : IsDyadicSubgroup R A) {a b : R} (ha : a ∈ A) (hb : b ∈ A) :
    a / b ∈ A := by
  rw [div_eq_mul_inv]
  exact hA.mul_mem ha (hA.inv_mem hb)

/-- For `x > 0`, `dyadicFloor R A x` belongs to `A`. -/
theorem IsDyadicSubgroup.dyadicFloor_mem (hA : IsDyadicSubgroup R A) {x : R} (hx : 0 < x) :
    dyadicFloor R A x ∈ A := by
  have hex := hA.exists_floor hx
  simp only [dyadicFloor, hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).1

/-- For `x > 0`, `dyadicFloor R A x ≤ x`. -/
theorem IsDyadicSubgroup.dyadicFloor_le (hA : IsDyadicSubgroup R A) {x : R} (hx : 0 < x) :
    dyadicFloor R A x ≤ x := by
  have hex := hA.exists_floor hx
  simp only [dyadicFloor, hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).2.1

/-- For `x > 0`, `x < 2 * dyadicFloor R A x`. -/
theorem IsDyadicSubgroup.lt_two_mul_dyadicFloor (hA : IsDyadicSubgroup R A) {x : R} (hx : 0 < x) :
    x < 2 * dyadicFloor R A x := by
  have hex := hA.exists_floor hx
  simp only [dyadicFloor, hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).2.2

/-- For `x ≤ 0`, `dyadicFloor R A x = 0`. -/
theorem IsDyadicSubgroup.dyadicFloor_of_nonpos (hA : IsDyadicSubgroup R A) {x : R} (hx : x ≤ 0) :
    dyadicFloor R A x = 0 := by
  have hno : ¬ ∃ a ∈ A, a ≤ x ∧ x < 2 * a := fun ⟨a, ha, hax, _⟩ ↦
    not_lt_of_ge (hax.trans hx) (hA.pos ha)
  simp only [dyadicFloor, hno, ↓reduceDIte]

section StrictOrdered

variable [IsStrictOrderedRing R]

/-- In a discrete dyadic subgroup, `a < b` implies `2 * a ≤ b`. -/
theorem IsDyadicSubgroup.two_mul_le_of_lt (hA : IsDyadicSubgroup R A) {a b : R}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a < b) : 2 * a ≤ b := by
  have ha_pos : 0 < a := hA.pos ha
  have h1 : 1 < b * a⁻¹ := by
    have := mul_lt_mul_of_pos_right hab (inv_pos.mpr ha_pos)
    rwa [mul_inv_cancel₀ ha_pos.ne'] at this
  have h2 : (2 : R) ≤ b * a⁻¹ := hA.two_le_of_one_lt (hA.mul_mem hb (hA.inv_mem ha)) h1
  have h3 := mul_le_mul_of_nonneg_right h2 ha_pos.le
  rwa [inv_mul_cancel_right₀ ha_pos.ne'] at h3

/-- Uniqueness of the dyadic floor: at most one `a ∈ A` satisfies `a ≤ x < 2 * a`. -/
theorem IsDyadicSubgroup.floor_unique (hA : IsDyadicSubgroup R A) {x a b : R}
    (ha : a ∈ A) (hb : b ∈ A) (hax : a ≤ x) (hxa : x < 2 * a) (hbx : b ≤ x) (hxb : x < 2 * b) :
    a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hab | hba
  · linarith [hA.two_mul_le_of_lt ha hb hab]
  · linarith [hA.two_mul_le_of_lt hb ha hba]

/-- Characterization of `dyadicFloor R A x = a` for `x > 0`. -/
theorem IsDyadicSubgroup.dyadicFloor_eq_iff (hA : IsDyadicSubgroup R A) {x a : R} (hx : 0 < x) :
    dyadicFloor R A x = a ↔ a ∈ A ∧ a ≤ x ∧ x < 2 * a := by
  refine ⟨fun h ↦ h ▸ ⟨hA.dyadicFloor_mem hx, hA.dyadicFloor_le hx, hA.lt_two_mul_dyadicFloor hx⟩,
    fun ⟨ha, hax, hxa⟩ ↦ hA.floor_unique (hA.dyadicFloor_mem hx) ha
      (hA.dyadicFloor_le hx) (hA.lt_two_mul_dyadicFloor hx) hax hxa⟩

/-- An element `x : R` belongs to `A` if and only if `0 < x` and `dyadicFloor R A x = x`. -/
theorem IsDyadicSubgroup.mem_iff_dyadicFloor_eq (hA : IsDyadicSubgroup R A) {x : R} :
    x ∈ A ↔ 0 < x ∧ dyadicFloor R A x = x := by
  refine ⟨fun hx ↦ ⟨hA.pos hx, (hA.dyadicFloor_eq_iff (hA.pos hx)).mpr
    ⟨hx, le_rfl, by linarith [hA.pos hx]⟩⟩, fun ⟨hx, heq⟩ ↦ heq ▸ hA.dyadicFloor_mem hx⟩

/-- Every `c ∈ A` satisfying `1 ≤ c < 2^n` is of the form `2^r` for some `r < n`. -/
theorem IsDyadicSubgroup.eq_two_pow_of_mem_Ico (hA : IsDyadicSubgroup R A) {c : R} (hc : c ∈ A)
    {n : ℕ} (h1 : 1 ≤ c) (hn : c < (2 : R) ^ n) : ∃ r < n, c = (2 : R) ^ r := by
  induction n with
  | zero =>
    rw [pow_zero] at hn
    linarith
  | succ n ih =>
    by_cases hlt : c < (2 : R) ^ n
    · obtain ⟨r, hr, rfl⟩ := ih hlt
      exact ⟨r, Nat.lt_succ_of_lt hr, rfl⟩
    · push Not at hlt
      have h2n_pos : (0 : R) < (2 : R) ^ n := by positivity
      let u : R := c * ((2 : R) ^ n)⁻¹
      have hu_mem : u ∈ A := hA.mul_mem hc (hA.inv_mem (hA.pow_mem hA.two_mem n))
      have hu1 : 1 ≤ u := by
        have := mul_le_mul_of_nonneg_right hlt (inv_nonneg.mpr h2n_pos.le)
        rwa [mul_inv_cancel₀ h2n_pos.ne'] at this
      have hu2 : u < 2 := by
        have hpow : (2 : R) ^ (n + 1) = 2 * (2 : R) ^ n := by ring
        rw [hpow] at hn
        have := mul_lt_mul_of_pos_right hn (inv_pos.mpr h2n_pos)
        rwa [mul_inv_cancel_right₀ h2n_pos.ne'] at this
      have hueq : u = 1 := by
        by_contra hne
        have hgt : 1 < u := lt_of_le_of_ne hu1 (Ne.symm hne)
        linarith [hA.two_le_of_one_lt hu_mem hgt]
      refine ⟨n, Nat.lt_succ_self n, ?_⟩
      have := congrArg (· * (2 : R) ^ n) hueq
      dsimp [u] at this
      rwa [inv_mul_cancel_right₀ h2n_pos.ne', one_mul] at this

/-- Every `c ∈ A` lying in `[2^z₁, 2^z₂]` (`z₁ ≤ z₂`) equals `2^z` for some `z ∈ [z₁, z₂]`. -/
theorem IsDyadicSubgroup.eq_two_zpow_of_zpow_le_zpow (hA : IsDyadicSubgroup R A) {c : R}
    (hc : c ∈ A) {z₁ z₂ : ℤ} (hz : z₁ ≤ z₂) (h₁ : (2 : R) ^ z₁ ≤ c) (h₂ : c ≤ (2 : R) ^ z₂) :
    ∃ z : ℤ, z₁ ≤ z ∧ z ≤ z₂ ∧ c = (2 : R) ^ z := by
  let k : ℕ := (z₂ - z₁).toNat
  have hk : (k : ℤ) = z₂ - z₁ := Int.toNat_of_nonneg (sub_nonneg.mpr hz)
  have hz₁_pos : (0 : R) < (2 : R) ^ (-z₁) := by positivity
  let u : R := c * (2 : R) ^ (-z₁)
  have hu_mem : u ∈ A := hA.mul_mem hc (hA.zpow_two_mem (-z₁))
  have hu1 : 1 ≤ u := by
    have := mul_le_mul_of_nonneg_right h₁ hz₁_pos.le
    rwa [← zpow_add₀ (by norm_num : (2 : R) ≠ 0), add_neg_cancel, zpow_zero] at this
  have huk : u < (2 : R) ^ (k + 1) := by
    have hle : u ≤ (2 : R) ^ k := by
      have := mul_le_mul_of_nonneg_right h₂ hz₁_pos.le
      rw [← zpow_add₀ (by norm_num : (2 : R) ≠ 0), show z₂ + -z₁ = (k : ℤ) by omega,
        zpow_natCast] at this
      exact this
    have hpow : (2 : R) ^ k < (2 : R) ^ (k + 1) := by
      have hpos : (0 : R) < (2 : R) ^ k := by positivity
      calc (2 : R) ^ k < 2 * (2 : R) ^ k := by linarith
        _ = (2 : R) ^ (k + 1) := by ring
    exact hle.trans_lt hpow
  obtain ⟨r, hr, hureq⟩ := hA.eq_two_pow_of_mem_Ico hu_mem hu1 huk
  refine ⟨z₁ + (r : ℤ), by omega, by omega, ?_⟩
  have hmul := congrArg (· * (2 : R) ^ z₁) hureq
  dsimp [u] at hmul
  rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : R) ≠ 0), neg_add_cancel, zpow_zero, mul_one,
    ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : R) ≠ 0), add_comm (r : ℤ) z₁] at hmul
  exact hmul

end StrictOrdered

end BasicProperties

/-! ### 2. Positive Roots and Euclidean Division in Real Closed Dyadic Subgroups -/

private lemma exists_pos_pow_eq_aux {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] : ∀ (n : ℕ), 1 ≤ n → ∀ {x : R}, 0 < x → ∃ y : R, 0 < y ∧ y ^ n = x := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn x hx
    by_cases hn1 : n = 1
    · subst hn1
      exact ⟨x, hx, pow_one x⟩
    · by_cases heven : n % 2 = 0
      · let m : ℕ := n / 2
        have hnm : n = 2 * m := by omega
        obtain ⟨u, hu_pos, hum⟩ := ih m (by omega) (by omega) hx
        obtain ⟨z, rfl⟩ := IsSquare.of_nonneg hu_pos.le
        have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hu_pos
        refine ⟨|z|, abs_pos.mpr hz0, ?_⟩
        rw [hnm, pow_mul, sq_abs, sq]
        exact hum
      · let k : ℕ := n / 2
        have hnk : n = 2 * k + 1 := by omega
        let p : R[X] := Polynomial.X ^ (2 * k + 1) - Polynomial.C x
        have hp_deg : p.natDegree = 2 * k + 1 := Polynomial.natDegree_X_pow_sub_C x
        obtain ⟨y, hy_root⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f := p) ⟨k, hp_deg⟩
        have hy_pow : y ^ (2 * k + 1) = x := by
          simpa [p, Polynomial.IsRoot.def, sub_eq_zero] using hy_root
        have hy_pos : 0 < y := by
          by_contra hle
          push Not at hle
          have hneg : (-y) ^ (2 * k + 1) = -x := by
            have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
            rw [hodd.neg_pow, hy_pow]
          have hnn : (0 : R) ≤ (-y) ^ (2 * k + 1) := pow_nonneg (neg_nonneg.mpr hle) _
          linarith
        exact ⟨y, hy_pos, hnk ▸ hy_pow⟩

/-- In a real closed strictly ordered field `R`, every `x > 0` admits a unique positive `n`-th root
for every `n ≥ 1`. -/
theorem existsUnique_pos_pow_eq_of_isRealClosed {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {x : R} (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n) :
    ∃! y : R, 0 < y ∧ y ^ n = x := by
  obtain ⟨y, hy_pos, hyn⟩ := exists_pos_pow_eq_aux n hn hx
  refine ⟨y, ⟨hy_pos, hyn⟩, fun z ⟨hz_pos, hzn⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (pow_lt_pow_left₀ hlt hz_pos.le (by omega)).ne (hzn.trans hyn.symm)
  · exact (pow_lt_pow_left₀ hgt hy_pos.le (by omega)).ne (hyn.trans hzn.symm)

/-- **Euclidean division by `n`-th powers**: in any real closed field `R` with discrete dyadic
subgroup `A`, every `a ∈ A` and `n ≥ 1` admits `r < n` and `b ∈ A` with `a = 2^r * b^n`. -/
theorem IsDyadicSubgroup.exists_eq_two_pow_mul_pow {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {A : Set R} (hA : IsDyadicSubgroup R A) {a : R}
    (ha : a ∈ A) {n : ℕ} (hn : 1 ≤ n) : ∃ r < n, ∃ b ∈ A, a = (2 : R) ^ r * b ^ n := by
  obtain ⟨y, ⟨hy_pos, hyn⟩, -⟩ := existsUnique_pos_pow_eq_of_isRealClosed (hA.pos ha) hn
  let b : R := dyadicFloor R A y
  have hb_mem : b ∈ A := hA.dyadicFloor_mem hy_pos
  have hb_pos : 0 < b := hA.pos hb_mem
  have hby : b ≤ y := hA.dyadicFloor_le hy_pos
  have hy2b : y < 2 * b := hA.lt_two_mul_dyadicFloor hy_pos
  have hbn_le : b ^ n ≤ a := hyn ▸ pow_le_pow_left₀ hb_pos.le hby n
  have ha_lt : a < (2 : R) ^ n * b ^ n := by
    rw [← hyn, ← mul_pow]
    exact pow_lt_pow_left₀ hy2b hy_pos.le (by omega)
  have hbn_pos : 0 < b ^ n := pow_pos hb_pos n
  let c : R := a * (b ^ n)⁻¹
  have hc_mem : c ∈ A := hA.mul_mem ha (hA.inv_mem (hA.pow_mem hb_mem n))
  have hc1 : 1 ≤ c := by
    have := mul_le_mul_of_nonneg_right hbn_le (inv_nonneg.mpr hbn_pos.le)
    rwa [mul_inv_cancel₀ hbn_pos.ne'] at this
  have hcn : c < (2 : R) ^ n := by
    have := mul_lt_mul_of_pos_right ha_lt (inv_pos.mpr hbn_pos)
    rwa [mul_inv_cancel_right₀ hbn_pos.ne'] at this
  obtain ⟨r, hr, hcr⟩ := hA.eq_two_pow_of_mem_Ico hc_mem hc1 hcn
  refine ⟨r, hr, b, hb_mem, ?_⟩
  have := congrArg (· * b ^ n) hcr
  dsimp [c] at this
  rwa [inv_mul_cancel_right₀ hbn_pos.ne'] at this

/-- If `(2 : R)^z = b^n` with `b ∈ A` and `n ≥ 1`, then `(n : ℤ) ∣ z`. -/
theorem IsDyadicSubgroup.dvd_of_two_zpow_eq_pow {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {A : Set R} (hA : IsDyadicSubgroup R A) {z : ℤ} {n : ℕ}
    (hn : 1 ≤ n) {b : R} (hb : b ∈ A) (heq : (2 : R) ^ z = b ^ n) : (n : ℤ) ∣ z := by
  have hnZ : (0 : ℤ) < (n : ℤ) := by omega
  let q : ℤ := z / (n : ℤ)
  let rℤ : ℤ := z % (n : ℤ)
  have hr0 : 0 ≤ rℤ := Int.emod_nonneg z hnZ.ne'
  have hrlt : rℤ < (n : ℤ) := Int.emod_lt_of_pos z hnZ
  let r : ℕ := rℤ.toNat
  have hr_eq : (r : ℤ) = rℤ := Int.toNat_of_nonneg hr0
  have hz_decomp : z = (n : ℤ) * q + (r : ℤ) := by
    rw [hr_eq]
    exact (Int.mul_ediv_add_emod z (n : ℤ)).symm
  let u : R := b * (2 : R) ^ (-q)
  have hu_mem : u ∈ A := hA.mul_mem hb (hA.zpow_two_mem (-q))
  have hu_pos : 0 < u := hA.pos hu_mem
  have hun : u ^ n = (2 : R) ^ r := by
    dsimp [u]
    rw [mul_pow, ← heq, ← zpow_natCast ((2 : R) ^ (-q)) n, ← zpow_mul, hz_decomp,
      zpow_add₀ (by norm_num : (2 : R) ≠ 0), mul_assoc,
      ← zpow_add₀ (by norm_num : (2 : R) ≠ 0),
      ← zpow_add₀ (by norm_num : (2 : R) ≠ 0),
      show (n : ℤ) * q + ((r : ℤ) + -q * (n : ℤ)) = (r : ℤ) by ring, zpow_natCast]
  have hu1 : 1 ≤ u := by
    by_contra hlt
    push Not at hlt
    have hpow : u ^ n < 1 := pow_lt_one₀ hu_pos.le hlt (by omega)
    have h1le : (1 : R) ≤ (2 : R) ^ r := one_le_pow₀ (by norm_num)
    linarith
  have hu2 : u < 2 := by
    by_contra hge
    push Not at hge
    have hpow : (2 : R) ^ n ≤ u ^ n := pow_le_pow_left₀ (by norm_num) hge n
    have hrn : r < n := by omega
    have hlt_pow : (2 : R) ^ r < (2 : R) ^ n :=
      pow_lt_pow_right₀ (by norm_num : (1 : R) < 2) hrn
    linarith
  have hueq : u = 1 := by
    by_contra hne
    exact not_le_of_gt hu2 (hA.two_le_of_one_lt hu_mem (lt_of_le_of_ne hu1 (Ne.symm hne)))
  rw [hueq, one_pow] at hun
  have hr_zero : r = 0 := by
    by_contra hr0'
    have hgt : (1 : R) < (2 : R) ^ r := one_lt_pow₀ (by norm_num) hr0'
    linarith
  refine ⟨q, ?_⟩
  rw [hz_decomp, hr_zero, Nat.cast_zero, add_zero]

/-! ### 3. Algebraic Floor Persistence and Real-Closure Lifting -/

/-- **Newton-Polygon Algebraic Floor Persistence**: if `F ⊆ R` is a dyadic-closed subfield and
`y > 0` in `R` is algebraic over `F`, then `(dyadicFloor R A y)^r ∈ F ∩ A` for some `r ≥ 1`. -/
theorem IsDyadicSubgroup.exists_pow_dyadicFloor_mem_of_isAlgebraic {R : Type*} [Field R]
    [LinearOrder R] [IsStrictOrderedRing R] {A : Set R} (hA : IsDyadicSubgroup R A)
    {F : Subfield R} (hF : IsDyadicClosedSubfield R A F) {y : R} (hy : 0 < y)
    (halg : IsAlgebraic F y) :
    ∃ r : ℕ, 1 ≤ r ∧ (dyadicFloor R A y) ^ r ∈ F ∧ (dyadicFloor R A y) ^ r ∈ A := by
  classical
  obtain ⟨P, hP0, hPy⟩ := halg
  let S : Finset ℕ := P.support
  have hS_sum : ∑ i ∈ S, (P.coeff i : R) * y ^ i = 0 := by
    have h1 : P.eval₂ (algebraMap F R) y = 0 := hPy
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def] at h1
    exact h1
  have hS_card : 2 ≤ S.card := by
    by_contra hlt
    have hle1 : S.card ≤ 1 := by omega
    rcases Finset.card_le_one_iff_subset_singleton.mp hle1 with ⟨j, hj⟩
    rcases S.eq_empty_or_nonempty with hEmpty | hne
    · exact hP0 (Polynomial.support_eq_empty.mp hEmpty)
    · obtain ⟨k, hk⟩ := hne
      have hkj : k = j := Finset.mem_singleton.mp (hj hk)
      subst hkj
      have hS_eq : S = {k} := Finset.Subset.antisymm hj (Finset.singleton_subset_iff.mpr hk)
      rw [hS_eq, Finset.sum_singleton, mul_eq_zero] at hS_sum
      rcases hS_sum with hc0 | hy0
      · exact (Polynomial.mem_support_iff.mp hk) (Subtype.ext hc0)
      · exact (pow_pos hy k).ne' hy0
  let n : ℕ := P.natDegree
  have hn_pos : 1 ≤ n := by
    have hsub : S ⊆ Finset.range (n + 1) := fun i hi ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi))
    have hcard_le : S.card ≤ n + 1 := (Finset.card_le_card hsub).trans (by simp)
    omega
  let a : R := dyadicFloor R A y
  have ha_mem : a ∈ A := hA.dyadicFloor_mem hy
  have ha_pos : 0 < a := hA.pos ha_mem
  have hay : a ≤ y := hA.dyadicFloor_le hy
  have hy2a : y < 2 * a := hA.lt_two_mul_dyadicFloor hy
  let d : ℕ → R := fun i ↦ dyadicFloor R A |(P.coeff i : R)|
  have hd_mem : ∀ i ∈ S, d i ∈ F ∧ d i ∈ A ∧ d i ≤ |(P.coeff i : R)| ∧
      |(P.coeff i : R)| < 2 * d i := by
    intro i hi
    have hci0 : (P.coeff i : R) ≠ 0 :=
      fun h0 ↦ (Polynomial.mem_support_iff.mp hi) (Subtype.ext h0)
    have habs_pos : 0 < |(P.coeff i : R)| := abs_pos.mpr hci0
    have habs_F : |(P.coeff i : R)| ∈ F := by
      rcases le_or_gt 0 (P.coeff i : R) with hnn | hneg
      · rw [abs_of_nonneg hnn]; exact (P.coeff i).property
      · rw [abs_of_neg hneg]; exact neg_mem (P.coeff i).property
    exact ⟨hF habs_F habs_pos, hA.dyadicFloor_mem habs_pos,
      hA.dyadicFloor_le habs_pos, hA.lt_two_mul_dyadicFloor habs_pos⟩
  obtain ⟨j, hjS, hj_max⟩ := S.exists_max_image (fun i ↦ d i * a ^ i)
    (Finset.card_pos.mp (by omega))
  let T : Finset ℕ := S.erase j
  have hT_nonempty : T.Nonempty :=
    (Finset.erase_nonempty hjS).mpr (Finset.one_lt_card.mp (by omega))
  have hT_card : T.card ≤ n := by
    have hsub : S ⊆ Finset.range (n + 1) := fun i hi ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi))
    have h1 : S.card ≤ n + 1 := (Finset.card_le_card hsub).trans (by simp)
    have h2 : T.card = S.card - 1 := Finset.card_erase_of_mem hjS
    omega
  have hex_i : ∃ i ∈ T, (2 : R) ^ (-(2 * (n : ℤ) + 2)) * (d j * a ^ j) < d i * a ^ i := by
    by_contra hall
    push Not at hall
    have hterm_lt : ∀ i ∈ T, |(P.coeff i : R) * y ^ i| <
        (2 : R) ^ (-(n : ℤ) - 1) * (d j * a ^ j) := by
      intro i hiT
      have hiS : i ∈ S := Finset.mem_of_mem_erase hiT
      obtain ⟨_, _, _, hci_lt⟩ := hd_mem i hiS
      have hyi_le : y ^ i ≤ (2 : R) ^ i * a ^ i := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hy.le hy2a.le i
      have hi_le_n : i ≤ n := Polynomial.le_natDegree_of_mem_supp i hiS
      have hpow_le : (2 : R) ^ i ≤ (2 : R) ^ n :=
        pow_le_pow_right₀ (by norm_num : (1 : R) ≤ 2) hi_le_n
      have h1 : |(P.coeff i : R) * y ^ i| < 2 * d i * ((2 : R) ^ n * a ^ i) := by
        rw [abs_mul, abs_of_pos (pow_pos hy i)]
        have hstep1 : |(P.coeff i : R)| * y ^ i < (2 * d i) * y ^ i :=
          mul_lt_mul_of_pos_right hci_lt (pow_pos hy i)
        have hstep2 : (2 * d i) * y ^ i ≤ (2 * d i) * ((2 : R) ^ n * a ^ i) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith [hA.pos (hd_mem i hiS).2.1])
          exact hyi_le.trans (mul_le_mul_of_nonneg_right hpow_le (pow_nonneg ha_pos.le i))
        exact hstep1.trans_le hstep2
      have h2 : 2 * d i * ((2 : R) ^ n * a ^ i) = (2 : R) ^ (n + 1) * (d i * a ^ i) := by ring
      have h3 : (2 : R) ^ (n + 1) * (d i * a ^ i) ≤
          (2 : R) ^ (n + 1) * ((2 : R) ^ (-(2 * (n : ℤ) + 2)) * (d j * a ^ j)) :=
        mul_le_mul_of_nonneg_left (hall i hiT) (by positivity)
      have h4 : (2 : R) ^ (n + 1) * ((2 : R) ^ (-(2 * (n : ℤ) + 2)) * (d j * a ^ j)) =
          (2 : R) ^ (-(n : ℤ) - 1) * (d j * a ^ j) := by
        rw [← zpow_natCast (2 : R) (n + 1), ← mul_assoc,
          ← zpow_add₀ (by norm_num : (2 : R) ≠ 0)]
        congr 2
        push_cast
        ring
      exact (h1.trans_le (h2 ▸ h3)).trans_eq h4
    have hj_bound : d j * a ^ j ≤ |(P.coeff j : R) * y ^ j| := by
      rw [abs_mul, abs_of_pos (pow_pos hy j)]
      exact mul_le_mul (hd_mem j hjS).2.2.1 (pow_le_pow_left₀ ha_pos.le hay j)
        (pow_nonneg ha_pos.le j) (abs_nonneg _)
    have hj_eq : (P.coeff j : R) * y ^ j = - ∑ i ∈ T, (P.coeff i : R) * y ^ i := by
      have := Finset.add_sum_erase S (fun i ↦ (P.coeff i : R) * y ^ i) hjS
      linarith
    have hsum_lt : ∑ i ∈ T, |(P.coeff i : R) * y ^ i| <
        (T.card : R) * ((2 : R) ^ (-(n : ℤ) - 1) * (d j * a ^ j)) := by
      simpa using Finset.sum_lt_sum_of_nonempty hT_nonempty hterm_lt
    have htri : |(P.coeff j : R) * y ^ j| ≤ ∑ i ∈ T, |(P.coeff i : R) * y ^ i| := by
      rw [hj_eq, abs_neg]
      exact Finset.abs_sum_le_sum_abs _ _
    have hcard_lt : (T.card : R) < (2 : R) ^ n := by
      have hlt_nat : T.card < 2 ^ n := lt_of_le_of_lt hT_card Nat.lt_two_pow_self
      exact_mod_cast hlt_nat
    have hpos_rhs : 0 < (2 : R) ^ (-(n : ℤ) - 1) * (d j * a ^ j) :=
      mul_pos (by positivity) (mul_pos (hA.pos (hd_mem j hjS).2.1) (pow_pos ha_pos j))
    have htot : d j * a ^ j < (2 : R) ^ n * ((2 : R) ^ (-(n : ℤ) - 1) * (d j * a ^ j)) :=
      lt_trans (hj_bound.trans_lt (htri.trans_lt hsum_lt))
        (mul_lt_mul_of_pos_right hcard_lt hpos_rhs)
    have hsimp : (2 : R) ^ n * ((2 : R) ^ (-(n : ℤ) - 1) * (d j * a ^ j)) =
        (1 / 2 : R) * (d j * a ^ j) := by
      rw [← zpow_natCast (2 : R) n, ← mul_assoc, ← zpow_add₀ (by norm_num : (2 : R) ≠ 0),
        show (n : ℤ) + (-(n : ℤ) - 1) = -1 by ring]
      norm_num [mul_assoc]
    rw [hsimp] at htot
    have hdj_pos : 0 < d j * a ^ j := mul_pos (hA.pos (hd_mem j hjS).2.1) (pow_pos ha_pos j)
    linarith
  obtain ⟨i, hiT, hi_low⟩ := hex_i
  have hiS : i ∈ S := Finset.mem_of_mem_erase hiT
  have hij_ne : i ≠ j := Finset.ne_of_mem_erase hiT
  have hi_up : d i * a ^ i ≤ d j * a ^ j := hj_max i hiS
  have hdi_F : d i ∈ F := (hd_mem i hiS).1
  have hdj_F : d j ∈ F := (hd_mem j hjS).1
  have hdi_A : d i ∈ A := (hd_mem i hiS).2.1
  have hdj_A : d j ∈ A := (hd_mem j hjS).2.1
  rcases lt_or_gt_of_ne hij_ne with hij | hji
  · let r : ℕ := j - i
    have hr1 : 1 ≤ r := by omega
    have haj : a ^ j = a ^ i * a ^ r := by rw [← pow_add, show i + r = j by omega]
    let c : R := (d j / d i) * a ^ r
    have hc_A : c ∈ A := hA.mul_mem (hA.div_mem hdj_A hdi_A) (hA.pow_mem ha_mem r)
    have hdi_pos : 0 < d i * a ^ i := mul_pos (hA.pos hdi_A) (pow_pos ha_pos i)
    have hc_lo : (2 : R) ^ (0 : ℤ) ≤ c := by
      rw [zpow_zero]
      have := (div_le_div_iff_of_pos_right hdi_pos).mpr (haj ▸ hi_up)
      rw [div_self hdi_pos.ne'] at this
      refine this.trans_eq ?_
      dsimp [c]; field_simp [(hA.pos hdi_A).ne', (pow_pos ha_pos i).ne']
    have hc_hi : c ≤ (2 : R) ^ (2 * (n : ℤ) + 2) := by
      have hpos2 : (0 : R) < (2 : R) ^ (2 * (n : ℤ) + 2) := by positivity
      have h1 := mul_lt_mul_of_pos_left hi_low hpos2
      rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : R) ≠ 0), add_neg_cancel, zpow_zero,
        one_mul, haj] at h1
      have h2 := (div_le_div_iff_of_pos_right hdi_pos).mpr h1.le
      rw [mul_div_cancel_right₀ _ hdi_pos.ne'] at h2
      refine (le_of_eq ?_).trans h2
      dsimp [c]; field_simp [(hA.pos hdi_A).ne', (pow_pos ha_pos i).ne']
    obtain ⟨z, _, _, hcz⟩ := hA.eq_two_zpow_of_zpow_le_zpow hc_A (by omega) hc_lo hc_hi
    have har : a ^ r = (2 : R) ^ z * (d i / d j) := by
      dsimp [c] at hcz
      rw [← hcz]
      field_simp [(hA.pos hdi_A).ne', (hA.pos hdj_A).ne']
    have h2F : (2 : R) ∈ F := by
      rw [← one_add_one_eq_two]; exact F.add_mem F.one_mem F.one_mem
    exact ⟨r, hr1, har ▸ F.mul_mem (F.zpow_mem h2F z) (F.div_mem hdi_F hdj_F),
      hA.pow_mem ha_mem r⟩
  · let r : ℕ := i - j
    have hr1 : 1 ≤ r := by omega
    have hai : a ^ i = a ^ j * a ^ r := by rw [← pow_add, show j + r = i by omega]
    let c : R := (d i / d j) * a ^ r
    have hc_A : c ∈ A := hA.mul_mem (hA.div_mem hdi_A hdj_A) (hA.pow_mem ha_mem r)
    have hdj_pos : 0 < d j * a ^ j := mul_pos (hA.pos hdj_A) (pow_pos ha_pos j)
    have hc_lo : (2 : R) ^ (-(2 * (n : ℤ) + 2)) ≤ c := by
      have h1 := (div_le_div_iff_of_pos_right hdj_pos).mpr (hai ▸ hi_low.le)
      rw [mul_div_cancel_right₀ _ hdj_pos.ne'] at h1
      refine h1.trans_eq ?_
      dsimp [c]; field_simp [(hA.pos hdj_A).ne', (pow_pos ha_pos j).ne']
    have hc_hi : c ≤ (2 : R) ^ (0 : ℤ) := by
      rw [zpow_zero]
      have h1 := (div_le_div_iff_of_pos_right hdj_pos).mpr (hai ▸ hi_up)
      rw [div_self hdj_pos.ne'] at h1
      refine (le_of_eq ?_).trans h1
      dsimp [c]; field_simp [(hA.pos hdj_A).ne', (pow_pos ha_pos j).ne']
    obtain ⟨z, _, _, hcz⟩ := hA.eq_two_zpow_of_zpow_le_zpow hc_A (by omega) hc_lo hc_hi
    have har : a ^ r = (2 : R) ^ z * (d j / d i) := by
      dsimp [c] at hcz
      rw [← hcz]
      field_simp [(hA.pos hdi_A).ne', (hA.pos hdj_A).ne']
    have h2F : (2 : R) ∈ F := by
      rw [← one_add_one_eq_two]; exact F.add_mem F.one_mem F.one_mem
    exact ⟨r, hr1, har ▸ F.mul_mem (F.zpow_mem h2F z) (F.div_mem hdj_F hdi_F),
      hA.pow_mem ha_mem r⟩

/-- If `F ⊆ R` is dyadic-closed inside a real closed field `R`, then `(algebraicClosure F R)` is
also dyadic-closed. -/
theorem IsDyadicSubgroup.isDyadicClosedSubfield_algebraicClosure {R : Type*} [Field R]
    [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] {A : Set R}
    (hA : IsDyadicSubgroup R A) {F : Subfield R} (hF : IsDyadicClosedSubfield R A F) :
    IsDyadicClosedSubfield R A (algebraicClosure F R).toSubfield := by
  intro y hy hy_pos
  let E := algebraicClosure F R
  have halg_E : IsAlgebraic F (⟨y, hy⟩ : E) := Algebra.IsAlgebraic.isAlgebraic _
  obtain ⟨P, hP0, hPy⟩ := halg_E
  have halg_R : IsAlgebraic F y := ⟨P, hP0, by
    change Polynomial.aeval (algebraMap E R ⟨y, hy⟩) P = 0
    rw [Polynomial.aeval_algebraMap_apply, hPy, map_zero]⟩
  obtain ⟨r, hr1, har_F, _⟩ := hA.exists_pow_dyadicFloor_mem_of_isAlgebraic hF hy_pos halg_R
  have _ : IsStrictOrderedRing E := E.toSubalgebra.toIsStrictOrderedRing
  have hu_mem_E : (dyadicFloor R A y) ^ r ∈ E :=
    E.algebraMap_mem ⟨(dyadicFloor R A y) ^ r, har_F⟩
  have hu_pos_E : (0 : E) < ⟨(dyadicFloor R A y) ^ r, hu_mem_E⟩ :=
    pow_pos (hA.pos (hA.dyadicFloor_mem hy_pos)) r
  obtain ⟨y₀, ⟨hy₀_pos, hy₀_pow⟩, -⟩ := existsUnique_pos_pow_eq_of_isRealClosed hu_pos_E hr1
  have hy₀_R : (y₀ : R) ^ r = (dyadicFloor R A y) ^ r := congrArg Subtype.val hy₀_pow
  have huniq := (existsUnique_pos_pow_eq_of_isRealClosed (x := (dyadicFloor R A y) ^ r)
    (pow_pos (hA.pos (hA.dyadicFloor_mem hy_pos)) r) hr1).unique
    ⟨hy₀_pos, hy₀_R⟩ ⟨hA.pos (hA.dyadicFloor_mem hy_pos), rfl⟩
  rw [← huniq]
  exact y₀.property

/-- **Artin–Schreier Real-Closure Lifting for Dyadic Subfields**: a strictly monotone ring
homomorphism `ι : F →+* R₂` on a dyadic-closed subfield `F ⊆ R₁` preserving `m`-th power
divisibility in `A` extends to `(algebraicClosure F R₁).toSubfield →+* R₂` preserving `A`. -/
theorem IsDyadicSubgroup.lift_algebraicClosure_preserves_dyadic {R₁ R₂ : Type*}
    [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁] [IsRealClosed R₁]
    [Field R₂] [LinearOrder R₂] [IsStrictOrderedRing R₂] [IsRealClosed R₂]
    {A₁ : Set R₁} {A₂ : Set R₂} (hA₁ : IsDyadicSubgroup R₁ A₁) (hA₂ : IsDyadicSubgroup R₂ A₂)
    {F : Subfield R₁} (hF : IsDyadicClosedSubfield R₁ A₁ F)
    (ι : F →+* R₂) (hι : StrictMono ι)
    (hdiv : ∀ (a : F) (m : ℕ), (a : R₁) ∈ A₁ → 1 ≤ m →
      (∃ b ∈ A₁, (a : R₁) = b ^ m) → (∃ b ∈ A₂, ι a = b ^ m)) :
    ∃ ι' : (algebraicClosure F R₁).toSubfield →+* R₂,
      StrictMono ι' ∧
      (∀ x : F, ι' ⟨(x : R₁), (algebraicClosure F R₁).algebraMap_mem x⟩ = ι x) ∧
      (∀ a : (algebraicClosure F R₁).toSubfield, (a : R₁) ∈ A₁ → ι' a ∈ A₂) := by
  let E₁ := algebraicClosure F R₁
  have _ : IsStrictOrderedRing E₁ := E₁.toSubalgebra.toIsStrictOrderedRing
  have _ : IsRealClosure F E₁ :=
    algebraicClosure.isRealClosure fun x hx ↦ IsSquare.of_nonneg (R := R₁) hx
  have hf_sq : ∀ x : F, 0 ≤ x → IsSquare (ι x) := fun x hx ↦
    IsSquare.of_nonneg (by simpa using hι.monotone hx)
  let g : E₁ →+* R₂ := IsRealClosure.liftRingHom (R := E₁) ι hf_sq
  have hg_mono : StrictMono g := by
    refine ((monotone_iff_map_nonneg g).mpr fun x hx ↦ ?_).strictMono_of_injective g.injective
    obtain ⟨s, rfl⟩ := IsSquare.of_nonneg hx
    rw [map_mul]
    exact mul_self_nonneg (g s)
  let g' : E₁.toSubfield →+* R₂ := g
  have hg_ext : ∀ x : F, g (algebraMap F E₁ x) = ι x :=
    IsRealClosure.liftRingHom_algebraMap (R := E₁) ι hf_sq
  refine ⟨g', hg_mono, fun x ↦ hg_ext x, fun a ha ↦ ?_⟩
  let aE : E₁ := ⟨a.val, a.property⟩
  have ha_pos : 0 < (a : R₁) := hA₁.pos ha
  have halg_E : IsAlgebraic F aE := Algebra.IsAlgebraic.isAlgebraic aE
  obtain ⟨P, hP0, hPa⟩ := halg_E
  have halg_R : IsAlgebraic F (a : R₁) := ⟨P, hP0, by
    change Polynomial.aeval (algebraMap E₁ R₁ aE) P = 0
    rw [Polynomial.aeval_algebraMap_apply, hPa, map_zero]⟩
  have hfl_eq : dyadicFloor R₁ A₁ (a : R₁) = (a : R₁) :=
    ((hA₁.mem_iff_dyadicFloor_eq).mp ha).2
  obtain ⟨r, hr1, hur_F, _⟩ := hA₁.exists_pow_dyadicFloor_mem_of_isAlgebraic hF ha_pos halg_R
  rw [hfl_eq] at hur_F
  let u : F := ⟨(a : R₁) ^ r, hur_F⟩
  have hu_A₁ : (u : R₁) ∈ A₁ := hA₁.pow_mem ha r
  obtain ⟨b₂, hb₂_A₂, hb₂_pow⟩ := hdiv u r hu_A₁ hr1 ⟨(a : R₁), ha, rfl⟩
  have hga_pos : 0 < g aE := by simpa using hg_mono (show (0 : E₁) < aE from ha_pos)
  have hga_pow : (g aE) ^ r = ι u := by
    have hpow_E : aE ^ r = algebraMap F E₁ u := Subtype.ext rfl
    rw [← map_pow, hpow_E]
    exact IsRealClosure.liftRingHom_algebraMap ι hf_sq u
  have huniq := (existsUnique_pos_pow_eq_of_isRealClosed (hA₂.pos hb₂_A₂ |> fun hb ↦
      hb₂_pow ▸ pow_pos hb r) hr1).unique
    ⟨hga_pos, hga_pow⟩ ⟨hA₂.pos hb₂_A₂, hb₂_pow.symm⟩
  exact huniq ▸ hb₂_A₂

/-- Every dyadic-closed subfield `F ⊆ R` inherits a discrete dyadic subgroup `Subtype.val ⁻¹' A`. -/
theorem IsDyadicSubgroup.isDyadicSubgroup_subfield {R : Type*} [Field R] [LinearOrder R]
    {A : Set R} (hA : IsDyadicSubgroup R A) {F : Subfield R}
    (hF : IsDyadicClosedSubfield R A F) : IsDyadicSubgroup F (Subtype.val ⁻¹' A) where
  one_mem := hA.one_mem
  pos _ ha := hA.pos ha
  mul_mem _ _ ha hb := hA.mul_mem ha hb
  inv_mem _ ha := hA.inv_mem ha
  two_mem := hA.two_mem
  two_le_of_one_lt _ ha h1 := hA.two_le_of_one_lt ha h1
  exists_floor x hx := by
    have hxR : (0 : R) < (x : R) := hx
    exact ⟨⟨dyadicFloor R A x.val, hF x.property hxR⟩, hA.dyadicFloor_mem hxR,
      hA.dyadicFloor_le hxR, hA.lt_two_mul_dyadicFloor hxR⟩

/-- **Purity**: if `E ⊆ R` is a real closed subfield of `R` (`IsRealClosed E`), then `b ∈ A` and
`b^m ∈ E` (`m ≥ 1`) imply `b ∈ E`. -/
theorem IsDyadicSubgroup.mem_subfield_of_pow_mem {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {A : Set R} (hA : IsDyadicSubgroup R A) {E : Subfield R}
    [IsRealClosed E] {b : R} (hb : b ∈ A) {m : ℕ} (hm : 1 ≤ m) (hbm : b ^ m ∈ E) : b ∈ E := by
  have _ : IsStrictOrderedRing E := E.toSubring.toIsStrictOrderedRing
  have hb_pos : 0 < b := hA.pos hb
  have hu_pos : (0 : E) < ⟨b ^ m, hbm⟩ := pow_pos hb_pos m
  obtain ⟨y, ⟨hy_pos, hym⟩, -⟩ := existsUnique_pos_pow_eq_of_isRealClosed hu_pos hm
  have hyR : (y : R) ^ m = b ^ m := congrArg Subtype.val hym
  have hy_posR : (0 : R) < (y : R) := hy_pos
  have heq : (y : R) = b := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (pow_lt_pow_left₀ hlt hy_posR.le (by omega)).ne hyR
    · exact (pow_lt_pow_left₀ hgt hb_pos.le (by omega)).ne hyR.symm
  exact heq ▸ y.property

/-- If `F ⊆ R₁` is dyadic-closed and `ι : F →+* R₂` is strictly monotone with `ι(F ∩ A₁) ⊆ A₂`,
then `ι` commutes with `dyadicFloor` on `F` and reflects membership in `A₂`. -/
theorem IsDyadicSubgroup.map_mem_iff_of_strictMono {R₁ R₂ : Type*}
    [Field R₁] [LinearOrder R₁]
    [Field R₂] [LinearOrder R₂] [IsStrictOrderedRing R₂]
    {A₁ : Set R₁} {A₂ : Set R₂} (hA₁ : IsDyadicSubgroup R₁ A₁) (hA₂ : IsDyadicSubgroup R₂ A₂)
    {F : Subfield R₁} (hF : IsDyadicClosedSubfield R₁ A₁ F)
    {ι : F →+* R₂} (hι : StrictMono ι) (hmem : ∀ a : F, (a : R₁) ∈ A₁ → ι a ∈ A₂) (x : F) :
    ι x ∈ A₂ ↔ (x : R₁) ∈ A₁ := by
  refine ⟨fun hιx ↦ ?_, hmem x⟩
  have hι_pos : 0 < ι x := hA₂.pos hιx
  have hx_posF : (0 : F) < x := by
    by_contra hle
    push Not at hle
    have := hι.monotone hle
    rw [map_zero] at this
    linarith
  have hx_pos : (0 : R₁) < (x : R₁) := hx_posF
  let a : F := ⟨dyadicFloor R₁ A₁ x.val, hF x.property hx_pos⟩
  have ha_A₁ : (a : R₁) ∈ A₁ := hA₁.dyadicFloor_mem hx_pos
  have hax : a ≤ x := hA₁.dyadicFloor_le hx_pos
  have hxa : x < 2 * a := hA₁.lt_two_mul_dyadicFloor hx_pos
  have hιa_A₂ : ι a ∈ A₂ := hmem a ha_A₁
  have hιax : ι a ≤ ι x := hι.monotone hax
  have hιxa : ι x < 2 * ι a := by
    have := hι hxa
    rwa [map_mul, map_ofNat] at this
  have heq : ι x = ι a := hA₂.floor_unique hιx hιa_A₂ le_rfl (by linarith) hιax hιxa
  have hxa_eq : x = a := hι.injective heq
  exact hxa_eq ▸ ha_A₁

/-- For a real closed, dyadic-closed subfield `E ⊆ R₁`, any strictly monotone `ι : E →+* R₂`
into a real closed field `R₂` with `ι(E ∩ A₁) ⊆ A₂` automatically preserves `m`-th power
divisibility between `A₁` and `A₂`. -/
theorem IsDyadicSubgroup.exists_pow_iff_of_isRealClosed_subfield {R₁ R₂ : Type*}
    [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁]
    [Field R₂] [LinearOrder R₂] [IsStrictOrderedRing R₂]
    {A₁ : Set R₁} {A₂ : Set R₂} (hA₁ : IsDyadicSubgroup R₁ A₁) (hA₂ : IsDyadicSubgroup R₂ A₂)
    {E : Subfield R₁} [IsRealClosed E] (hE : IsDyadicClosedSubfield R₁ A₁ E)
    {ι : E →+* R₂} (hι : StrictMono ι) (hmem : ∀ a : E, (a : R₁) ∈ A₁ → ι a ∈ A₂)
    (a : E) (ha : (a : R₁) ∈ A₁) {m : ℕ} (hm : 1 ≤ m) :
    (∃ b ∈ A₁, (a : R₁) = b ^ m) ↔ (∃ b ∈ A₂, ι a = b ^ m) := by
  have _ : IsStrictOrderedRing E := E.toSubring.toIsStrictOrderedRing
  constructor
  · rintro ⟨b₁, hb₁, hab₁⟩
    have hb₁_E : b₁ ∈ E := hA₁.mem_subfield_of_pow_mem hb₁ hm (hab₁ ▸ a.property)
    refine ⟨ι ⟨b₁, hb₁_E⟩, hmem ⟨b₁, hb₁_E⟩ hb₁, ?_⟩
    rw [← map_pow]
    exact congrArg ι (Subtype.ext hab₁)
  · rintro ⟨b₂, hb₂, hab₂⟩
    have ha_posE : (0 : E) < a := hA₁.pos ha
    obtain ⟨y, ⟨hy_pos, hym⟩, -⟩ := existsUnique_pos_pow_eq_of_isRealClosed ha_posE hm
    have hιy_pos : 0 < ι y := by simpa using hι hy_pos
    have hιy_pow : (ι y) ^ m = b₂ ^ m := by
      rw [← map_pow, hym, hab₂]
    have hb₂_pos : 0 < b₂ := hA₂.pos hb₂
    have hιy_eq : ι y = b₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (pow_lt_pow_left₀ hlt hιy_pos.le (by omega)).ne hιy_pow
      · exact (pow_lt_pow_left₀ hgt hb₂_pos.le (by omega)).ne hιy_pow.symm
    have hy_A₁ : (y : R₁) ∈ A₁ :=
      (hA₁.map_mem_iff_of_strictMono hA₂ hE hι hmem y).mp (hιy_eq ▸ hb₂)
    exact ⟨(y : R₁), hy_A₁, (congrArg Subtype.val hym).symm⟩

/-! ### 4. Realization on `ℝ` and Prime Real Closures `algebraicClosure ℚ R` -/

/-- `{x : ℝ | ∃ z : ℤ, x = 2^z}` (`2^ℤ ⊆ ℝ`) is a discrete dyadic subgroup of `ℝ`. -/
theorem isDyadicSubgroup_realPow2Set :
    IsDyadicSubgroup ℝ {x : ℝ | ∃ z : ℤ, x = (2 : ℝ) ^ z} where
  one_mem := ⟨0, (zpow_zero (2 : ℝ)).symm⟩
  pos := by rintro _ ⟨z, rfl⟩; positivity
  mul_mem := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) a b).symm⟩
  inv_mem := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, (zpow_neg (2 : ℝ) a).symm⟩
  two_mem := ⟨1, (zpow_one (2 : ℝ)).symm⟩
  two_le_of_one_lt := by
    rintro _ ⟨z, rfl⟩ h1
    by_cases hz0 : z ≤ 0
    · have hle : (2 : ℝ) ^ z ≤ (2 : ℝ) ^ (0 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hz0
      rw [zpow_zero] at hle
      linarith
    · have hz1 : (1 : ℤ) ≤ z := by omega
      have hge : (2 : ℝ) ^ (1 : ℤ) ≤ (2 : ℝ) ^ z :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hz1
      rwa [zpow_one] at hge
  exists_floor := by
    classical
    intro x hx
    obtain ⟨n₁, hn₁⟩ := exists_nat_gt (max x 0)
    have hz₁ : x < (2 : ℝ) ^ (n₁ : ℤ) := by
      have hlt_pow : n₁ < 2 ^ n₁ := Nat.lt_two_pow_self
      have hcast : (n₁ : ℝ) < (2 : ℝ) ^ (n₁ : ℤ) := by
        rw [zpow_natCast]; exact_mod_cast hlt_pow
      exact ((le_max_left x 0).trans_lt hn₁).trans hcast
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt (max x⁻¹ 0)
    have hz₀ : (2 : ℝ) ^ (-(n₀ : ℤ)) < x := by
      have hlt_pow : n₀ < 2 ^ n₀ := Nat.lt_two_pow_self
      have hcast : x⁻¹ < (2 : ℝ) ^ (n₀ : ℤ) := by
        have h1 : (n₀ : ℝ) < (2 : ℝ) ^ (n₀ : ℤ) := by
          rw [zpow_natCast]; exact_mod_cast hlt_pow
        exact ((le_max_left x⁻¹ 0).trans_lt hn₀).trans h1
      rw [zpow_neg]
      exact (inv_lt_comm₀ (by positivity) hx).mpr hcast
    let z₀ : ℤ := -(n₀ : ℤ)
    let z₁ : ℤ := (n₁ : ℤ)
    have hlt_z : z₀ < z₁ := by
      by_contra hge
      push Not at hge
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hge
      linarith
    have hex_k : ∃ k : ℕ, x < (2 : ℝ) ^ (z₀ + (k : ℤ)) := by
      refine ⟨(z₁ - z₀).toNat, ?_⟩
      rw [Int.toNat_of_nonneg (by omega), show z₀ + (z₁ - z₀) = z₁ by ring]
      exact hz₁
    let k : ℕ := Nat.find hex_k
    have hk_spec : x < (2 : ℝ) ^ (z₀ + (k : ℤ)) := Nat.find_spec hex_k
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have h0 : k = 0 := by omega
      rw [h0, Nat.cast_zero, add_zero] at hk_spec
      linarith
    have hk_min : ¬ x < (2 : ℝ) ^ (z₀ + ((k - 1 : ℕ) : ℤ)) :=
      Nat.find_min hex_k (by omega)
    push Not at hk_min
    let z : ℤ := z₀ + ((k - 1 : ℕ) : ℤ)
    refine ⟨(2 : ℝ) ^ z, ⟨z, rfl⟩, hk_min, ?_⟩
    have hsucc : z₀ + (k : ℤ) = z + 1 := by
      dsimp [z]; omega
    rw [hsucc, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm] at hk_spec
    exact hk_spec

private lemma isDyadicClosedSubfield_ratFieldRange {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {A : Set R} (hA : IsDyadicSubgroup R A) :
    IsDyadicClosedSubfield R A (algebraMap ℚ R).fieldRange ∧
      ∀ x ∈ (algebraMap ℚ R).fieldRange, x ∈ A → ∃ z : ℤ, x = (2 : R) ^ z := by
  let Q_R : Subfield R := (algebraMap ℚ R).fieldRange
  have hfloor_bot : ∀ x ∈ Q_R, 0 < x → ∃ z : ℤ, dyadicFloor R A x = (2 : R) ^ z := by
    intro x hx hx_pos
    obtain ⟨q, hq⟩ := hx
    rw [eq_ratCast] at hq
    subst hq
    have hq_pos : (0 : ℚ) < q := by exact_mod_cast hx_pos
    have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
    obtain ⟨_, ⟨z, rfl⟩, hlo, hhi⟩ := isDyadicSubgroup_realPow2Set.exists_floor hqR_pos
    have hlo_q : (2 : ℚ) ^ z ≤ q := by
      rw [← Rat.cast_le (K := ℝ)]
      push_cast
      exact hlo
    have hhi_q : q < 2 * (2 : ℚ) ^ z := by
      rw [← Rat.cast_lt (K := ℝ)]
      push_cast
      exact hhi
    have hlo_R : (2 : R) ^ z ≤ (q : R) := by
      have := (Rat.cast_le (K := R)).mpr hlo_q
      push_cast at this
      exact this
    have hhi_R : (q : R) < 2 * (2 : R) ^ z := by
      have := (Rat.cast_lt (K := R)).mpr hhi_q
      push_cast at this
      exact this
    exact ⟨z, (hA.dyadicFloor_eq_iff hx_pos).mpr ⟨hA.zpow_two_mem z, hlo_R, hhi_R⟩⟩
  have h2Q : (2 : R) ∈ Q_R := by
    rw [← one_add_one_eq_two]; exact Q_R.add_mem Q_R.one_mem Q_R.one_mem
  refine ⟨fun x hx hx_pos ↦ ?_, fun x hx hxA ↦ ?_⟩
  · obtain ⟨z, hz⟩ := hfloor_bot x hx hx_pos
    rw [hz]
    exact Q_R.zpow_mem h2Q z
  · obtain ⟨z, hz⟩ := hfloor_bot x hx (hA.pos hxA)
    exact ⟨z, ((hA.mem_iff_dyadicFloor_eq).mp hxA).2.symm.trans hz⟩

/-- In any real closed field `R` with discrete dyadic subgroup `A`, the intersection of `A` with
`algebraicClosure ℚ R` consists precisely of the integer powers `(2 : algebraicClosure ℚ R)^z`. -/
theorem IsDyadicSubgroup.preimage_algebraicClosure_rat {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {A : Set R} (hA : IsDyadicSubgroup R A) :
    (Subtype.val ⁻¹' A : Set (algebraicClosure ℚ R)) =
      {y : algebraicClosure ℚ R | ∃ z : ℤ, y = (2 : algebraicClosure ℚ R) ^ z} := by
  let Q_R : Subfield R := (algebraMap ℚ R).fieldRange
  ext y
  change (y : R) ∈ A ↔ ∃ z : ℤ, y = (2 : algebraicClosure ℚ R) ^ z
  constructor
  · intro hyA
    obtain ⟨hbot_closed, hbot_pow2⟩ := isDyadicClosedSubfield_ratFieldRange hA
    have halg_Q : IsAlgebraic ℚ y := Algebra.IsAlgebraic.isAlgebraic y
    obtain ⟨P, hP0, hPy⟩ := halg_Q
    let f : ℚ →+* Q_R := (algebraMap ℚ R).codRestrict Q_R fun q ↦ ⟨q, rfl⟩
    have hf_inj : Function.Injective f := fun a b h ↦
      (algebraMap ℚ R).injective (congrArg Subtype.val h)
    have halg_bot : IsAlgebraic Q_R (y : R) := by
      refine ⟨P.map f, Polynomial.map_ne_zero_iff hf_inj |>.mpr hP0, ?_⟩
      have hPyR : Polynomial.aeval (y : R) P = 0 := by
        change Polynomial.aeval (algebraMap (algebraicClosure ℚ R) R y) P = 0
        rw [Polynomial.aeval_algebraMap_apply, hPy, map_zero]
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap Q_R R).comp f = algebraMap ℚ R := by ext q; rfl
      rwa [hcomp, ← Polynomial.aeval_def]
    have hy_pos : 0 < (y : R) := hA.pos hyA
    obtain ⟨r, hr1, har_bot, har_A⟩ :=
      hA.exists_pow_dyadicFloor_mem_of_isAlgebraic hbot_closed hy_pos halg_bot
    have hfl_eq : dyadicFloor R A (y : R) = (y : R) :=
      ((hA.mem_iff_dyadicFloor_eq).mp hyA).2
    rw [hfl_eq] at har_bot har_A
    obtain ⟨w, hw⟩ := hbot_pow2 ((y : R) ^ r) har_bot har_A
    obtain ⟨z, rfl⟩ := hA.dvd_of_two_zpow_eq_pow hr1 hyA hw.symm
    have hpow_eq : (y : R) ^ r = ((2 : R) ^ z) ^ r := by
      rw [hw, mul_comm, zpow_mul, zpow_natCast]
    have huniq := (existsUnique_pos_pow_eq_of_isRealClosed
      (pow_pos (by positivity : (0 : R) < (2 : R) ^ z) r) hr1).unique
      ⟨hy_pos, hpow_eq⟩ ⟨by positivity, rfl⟩
    exact ⟨z, Subtype.ext huniq⟩
  · rintro ⟨z, rfl⟩
    exact hA.zpow_two_mem z

/-- In any real closed field `R` with discrete dyadic subgroup `A`, `Subtype.val ⁻¹' A` is a
discrete dyadic subgroup of `algebraicClosure ℚ R`. -/
theorem IsDyadicSubgroup.isDyadicSubgroup_algebraicClosure_rat {R : Type*} [Field R]
    [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] {A : Set R}
    (hA : IsDyadicSubgroup R A) :
    IsDyadicSubgroup (algebraicClosure ℚ R) (Subtype.val ⁻¹' A) := by
  let E₀ := algebraicClosure ℚ R
  let Q_R : Subfield R := (algebraMap ℚ R).fieldRange
  obtain ⟨hbot_closed, _⟩ := isDyadicClosedSubfield_ratFieldRange hA
  have _ : IsStrictOrderedRing E₀ := E₀.toSubalgebra.toIsStrictOrderedRing
  have _ : IsRealClosure ℚ E₀ :=
    algebraicClosure.isRealClosure fun x hx ↦
      IsSquare.of_nonneg (R := R) (by rw [eq_ratCast]; exact Rat.cast_nonneg.mpr hx)
  have _ : IsRealClosed E₀.toSubfield := inferInstanceAs (IsRealClosed E₀)
  have hclosed_E₀ : IsDyadicClosedSubfield R A E₀.toSubfield := by
    intro x hx hx_pos
    have halg_Q : IsAlgebraic ℚ (⟨x, hx⟩ : E₀) := Algebra.IsAlgebraic.isAlgebraic _
    obtain ⟨P, hP0, hPx⟩ := halg_Q
    let f : ℚ →+* Q_R := (algebraMap ℚ R).codRestrict Q_R fun q ↦ ⟨q, rfl⟩
    have hf_inj : Function.Injective f := fun a b h ↦
      (algebraMap ℚ R).injective (congrArg Subtype.val h)
    have halg_bot : IsAlgebraic Q_R x := by
      refine ⟨P.map f, (Polynomial.map_ne_zero_iff hf_inj).mpr hP0, ?_⟩
      have hPxR : Polynomial.aeval x P = 0 := by
        change Polynomial.aeval (algebraMap E₀ R ⟨x, hx⟩) P = 0
        rw [Polynomial.aeval_algebraMap_apply, hPx, map_zero]
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap Q_R R).comp f = algebraMap ℚ R := by ext q; rfl
      rwa [hcomp, ← Polynomial.aeval_def]
    obtain ⟨r, hr1, har_Q, _⟩ :=
      hA.exists_pow_dyadicFloor_mem_of_isAlgebraic hbot_closed hx_pos halg_bot
    obtain ⟨q, hq⟩ := har_Q
    have har_E₀ : (dyadicFloor R A x) ^ r ∈ E₀.toSubfield := by
      rw [← hq]
      change algebraMap E₀ R (algebraMap ℚ E₀ q) ∈ E₀
      exact E₀.algebraMap_mem q
    exact hA.mem_subfield_of_pow_mem (hA.dyadicFloor_mem hx_pos) hr1 har_E₀
  exact hA.isDyadicSubgroup_subfield hclosed_E₀

end PaperLib.ModelTheory.OMinimality

