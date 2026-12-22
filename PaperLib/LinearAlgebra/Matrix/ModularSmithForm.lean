/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Field.ZMod
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Coefficient Extraction and Smith Normal Form over $\mathbb{Z}_{q^b}$

This module develops the prime-power coefficient extraction map
$\tau_q : \mathbb{Z}_{q^b} \to \mathbb{Z}_q$ on the ideal $q^{b-1}\mathbb{Z}_{q^b}$, a
rectangular Smith normal form over $\mathbb{Z}_{q^b}$ for prime $q$, and the resulting rank bound
for $\tau_q$ applied entrywise to matrix products lying in $q^{b-1}\mathbb{Z}_{q^b}$. All
definitions and results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `ZMod.tauCoeff`: the coefficient extraction map
  $\tau_q(a) = \lfloor a.\mathrm{val} / q^{b-1} \rfloor \bmod q$ from $\mathbb{Z}_{q^b}$ to
  $\mathbb{Z}_q$.
* `Matrix.IsSmithDiagonal`: predicate characterizing rectangular matrices having at most one
  nonzero entry in each row and column.

## Main results

* `ZMod.tauCoeff_def`, `ZMod.tauCoeff_apply`, `ZMod.tauCoeff_zero`, `ZMod.tauCoeff_mul_pow`,
  `ZMod.eq_pow_mul_div_of_dvd`, `ZMod.dvd_val_pow_mul`,
  `ZMod.natCast_pow_sub_one_dvd_iff_dvd_val`, `ZMod.tauCoeff_add_of_dvd`,
  `ZMod.tauCoeff_sum_of_dvd`, `ZMod.tauCoeff_mul_of_dvd`,
  `ZMod.tauCoeff_ne_zero_of_dvd_of_ne_zero`: ideal-membership equivalence in $\mathbb{Z}_{q^b}$,
  $\mathbb{Z}_{q^b}$-linearity of `ZMod.tauCoeff` on $q^{b-1}\mathbb{Z}_{q^b}$, and nonvanishing on
  nonzero ideal elements.
* `Matrix.isSmithDiagonal_def`, `Matrix.isSmithDiagonal_iff`, `Matrix.isSmithDiagonal_zero`,
  `Matrix.isSmithDiagonal_diagonal`, `Matrix.isSmithDiagonal_one`,
  `Matrix.isSmithDiagonal_transpose`: basic API and closure properties of `Matrix.IsSmithDiagonal`.
* `Matrix.exists_smith_normal_form_zmod_pow`: every finite rectangular matrix over
  $\mathbb{Z}_{q^b}$ ($q$ prime) factors as $X = A D B$ with invertible $A, B$ and a Smith
  diagonal matrix $D$ supported on at most $|N|$ rows.
* `Matrix.rank_tauCoeff_mul_le`, `Matrix.rank_tauCoeff_mul_le_of_dvd_val`: if
  $X \in \mathbb{Z}_{q^b}^{M \times n}$ and $Y \in \mathbb{Z}_{q^b}^{n \times N}$ have product
  entries in $q^{b-1}\mathbb{Z}_{q^b}$, then the $\mathbb{F}_q$-matrix $(\tau_q((XY)_{ij}))$ has
  rank at most $n$.
* `Matrix.rank_tauCoeff_mul_le_witness_fin2`,
  `Matrix.not_rank_tauCoeff_mul_le_without_dvd_witness`,
  `Matrix.not_isSmithDiagonal_witness_fin2`: concrete $2 \times 2$ witnesses over $\mathbb{Z}_4$
  showing sharpness of the rank bound and ideal-divisibility hypothesis, and a non-diagonal matrix
  refuting `Matrix.IsSmithDiagonal`.

## References

* J. A. Howell, *Spans in the module $(\mathbb{Z}_m)^s$*, Linear and Multilinear Algebra **19**
  (1986), no. 1, 67–77, `doi:10.1080/03081088608817705`.
* C. C. Mac Duffee, *The Theory of Matrices*, Ergebnisse der Mathematik und ihrer Grenzgebiete,
  Vol. 2, Springer, Berlin, 1933, `doi:10.1007/978-3-642-99234-6`, `ISBN 978-3-642-98421-1`.
* N. Bourbaki, *Algebra. I. Chapters 1–3*, Springer-Verlag, Berlin, 1998, `ISBN 3-540-64243-9`.
* Sidhant Saraogi, *Improved Subexponential Upper Bounds for $3$-Restricted Matching Vector
  Families*, arXiv:2608.27859 (2026) (source licensed under CC BY 4.0).

## Tags

Smith normal form, prime-power modular ring, ZMod, matrix rank, coefficient extraction
-/

public section

namespace ZMod

/-! ### Part 1: The coefficient extraction map on prime-power modular rings -/

/-- For `a : ZMod (q ^ b)`, `ZMod.tauCoeff q b a : ZMod q` extracts the coefficient of
`q ^ (b - 1)` modulo `q`, defined as `((a.val / q ^ (b - 1) : ℕ) : ZMod q)`. On the ideal
`q ^ (b - 1) * ZMod (q ^ b)`, this behaves as a `ZMod (q ^ b)`-linear map into `ZMod q`. -/
def tauCoeff (q b : ℕ) (a : ZMod (q ^ b)) : ZMod q :=
  ((a.val / q ^ (b - 1) : ℕ) : ZMod q)

/-- Definitional equation for `ZMod.tauCoeff`. -/
theorem tauCoeff_def (q b : ℕ) :
    tauCoeff q b = fun a : ZMod (q ^ b) ↦ ((a.val / q ^ (b - 1) : ℕ) : ZMod q) := by
  rfl

/-- Entrywise evaluation of `ZMod.tauCoeff`. -/
theorem tauCoeff_apply (q b : ℕ) (a : ZMod (q ^ b)) :
    tauCoeff q b a = ((a.val / q ^ (b - 1) : ℕ) : ZMod q) := by
  rfl

/-- `ZMod.tauCoeff` sends `0` to `0`. -/
@[simp]
theorem tauCoeff_zero (q b : ℕ) : tauCoeff q b 0 = 0 := by
  simp [tauCoeff_apply]

private theorem val_pow_mul {q b : ℕ} (hq : 0 < q) (hb : 1 ≤ b) (c : ZMod (q ^ b)) :
    (((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) * c).val = q ^ (b - 1) * (c.val % q) := by
  have : NeZero (q ^ b) := ⟨pow_ne_zero b hq.ne'⟩
  have hqb : q ^ b = q ^ (b - 1) * q := by
    rw [← pow_succ, Nat.sub_add_cancel hb]
  have h1 : (((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) * c) =
      ((q ^ (b - 1) * c.val : ℕ) : ZMod (q ^ b)) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  have hmod : (q ^ (b - 1) * c.val) % (q ^ b) = q ^ (b - 1) * (c.val % q) := by
    conv_lhs => rhs; rw [hqb]
    exact Nat.mul_mod_mul_left (q ^ (b - 1)) c.val q
  rw [h1, ZMod.val_natCast, hmod]

/-- For `0 < q` and `1 ≤ b`, `tauCoeff q b (q ^ (b - 1) * c) = ZMod.cast c`. -/
theorem tauCoeff_mul_pow {q b : ℕ} (hq : 0 < q) (hb : 1 ≤ b) (c : ZMod (q ^ b)) :
    tauCoeff q b (((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) * c) = ZMod.cast c := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [tauCoeff_apply, val_pow_mul hq hb c, Nat.mul_div_right _ (pow_pos hq (b - 1)),
    ZMod.cast_eq_val, ZMod.natCast_mod]

/-- Any `a : ZMod (q ^ b)` with `q ^ (b - 1) ∣ a.val` factors in `ZMod (q ^ b)` as
`q ^ (b - 1)` times `((a.val / q ^ (b - 1) : ℕ) : ZMod (q ^ b))`. -/
theorem eq_pow_mul_div_of_dvd {q b : ℕ} (hq : 0 < q) {a : ZMod (q ^ b)}
    (ha : q ^ (b - 1) ∣ a.val) :
    a = ((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) * ((a.val / q ^ (b - 1) : ℕ) : ZMod (q ^ b)) := by
  have : NeZero (q ^ b) := ⟨pow_ne_zero b hq.ne'⟩
  rw [← Nat.cast_mul, Nat.mul_div_cancel' ha, ZMod.natCast_zmod_val]

/-- Any multiple `q ^ (b - 1) * c` in `ZMod (q ^ b)` has `.val` divisible by `q ^ (b - 1)`. -/
theorem dvd_val_pow_mul {q b : ℕ} (hq : 0 < q) (hb : 1 ≤ b) (c : ZMod (q ^ b)) :
    q ^ (b - 1) ∣ (((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) * c).val := by
  rw [val_pow_mul hq hb c]
  exact dvd_mul_right (q ^ (b - 1)) (c.val % q)

/-- For `0 < q` and `1 ≤ b`, ring divisibility by `((q ^ (b - 1) : ℕ) : ZMod (q ^ b))` is
equivalent to natural-number divisibility `q ^ (b - 1) ∣ a.val`. -/
theorem natCast_pow_sub_one_dvd_iff_dvd_val {q b : ℕ} (hq : 0 < q) (hb : 1 ≤ b)
    {a : ZMod (q ^ b)} :
    ((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) ∣ a ↔ q ^ (b - 1) ∣ a.val := by
  constructor
  · rintro ⟨c, rfl⟩
    exact dvd_val_pow_mul hq hb c
  · intro ha
    exact ⟨((a.val / q ^ (b - 1) : ℕ) : ZMod (q ^ b)), eq_pow_mul_div_of_dvd hq ha⟩

/-- Additivity of `ZMod.tauCoeff` and closure of `q ^ (b - 1) ∣ _.val` under addition. -/
theorem tauCoeff_add_of_dvd {q b : ℕ} (hq : 0 < q) (hb : 1 ≤ b)
    {a₁ a₂ : ZMod (q ^ b)} (ha₁ : q ^ (b - 1) ∣ a₁.val) (ha₂ : q ^ (b - 1) ∣ a₂.val) :
    (q ^ (b - 1) ∣ (a₁ + a₂).val) ∧
      tauCoeff q b (a₁ + a₂) = tauCoeff q b a₁ + tauCoeff q b a₂ := by
  let c₁ : ZMod (q ^ b) := ((a₁.val / q ^ (b - 1) : ℕ) : ZMod (q ^ b))
  let c₂ : ZMod (q ^ b) := ((a₂.val / q ^ (b - 1) : ℕ) : ZMod (q ^ b))
  have h₁ : a₁ = ((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) * c₁ := eq_pow_mul_div_of_dvd hq ha₁
  have h₂ : a₂ = ((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) * c₂ := eq_pow_mul_div_of_dvd hq ha₂
  have hsum : a₁ + a₂ = ((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) * (c₁ + c₂) := by
    rw [h₁, h₂, mul_add]
  refine ⟨hsum ▸ dvd_val_pow_mul hq hb (c₁ + c₂), ?_⟩
  have hdvd : q ∣ q ^ b := dvd_pow_self q (by omega)
  rw [hsum, tauCoeff_mul_pow hq hb, ZMod.cast_add hdvd c₁ c₂]
  have ht₁ : tauCoeff q b a₁ = ZMod.cast c₁ := by rw [h₁, tauCoeff_mul_pow hq hb]
  have ht₂ : tauCoeff q b a₂ = ZMod.cast c₂ := by rw [h₂, tauCoeff_mul_pow hq hb]
  rw [ht₁, ht₂]

/-- Finite-sum linearity of `ZMod.tauCoeff` on elements whose `.val` is divisible by
`q ^ (b - 1)`. -/
theorem tauCoeff_sum_of_dvd {q b : ℕ} (hq : 0 < q) (hb : 1 ≤ b) {ι : Type*}
    (s : Finset ι) (f : ι → ZMod (q ^ b)) (hf : ∀ i ∈ s, q ^ (b - 1) ∣ (f i).val) :
    (q ^ (b - 1) ∣ (∑ i ∈ s, f i).val) ∧
      tauCoeff q b (∑ i ∈ s, f i) = ∑ i ∈ s, tauCoeff q b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfi : q ^ (b - 1) ∣ (f i).val := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, q ^ (b - 1) ∣ (f j).val :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rcases ih hfs with ⟨hdvd_s, htau_s⟩
    rcases tauCoeff_add_of_dvd hq hb hfi hdvd_s with ⟨hdvd_ins, htau_ins⟩
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨hdvd_ins, htau_ins.trans (by rw [htau_s])⟩

/-- Scalar equivariance of `ZMod.tauCoeff` on `q ^ (b - 1) * ZMod (q ^ b)`. -/
theorem tauCoeff_mul_of_dvd {q b : ℕ} (hq : 0 < q) (hb : 1 ≤ b)
    (r : ZMod (q ^ b)) {a : ZMod (q ^ b)} (ha : q ^ (b - 1) ∣ a.val) :
    (q ^ (b - 1) ∣ (r * a).val) ∧
      tauCoeff q b (r * a) = (ZMod.cast r : ZMod q) * tauCoeff q b a := by
  let c : ZMod (q ^ b) := ((a.val / q ^ (b - 1) : ℕ) : ZMod (q ^ b))
  have h₁ : a = ((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) * c := eq_pow_mul_div_of_dvd hq ha
  have hmul : r * a = ((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) * (r * c) := by
    rw [h₁]; ring
  refine ⟨hmul ▸ dvd_val_pow_mul hq hb (r * c), ?_⟩
  have hdvd : q ∣ q ^ b := dvd_pow_self q (by omega)
  rw [hmul, tauCoeff_mul_pow hq hb, ZMod.cast_mul hdvd r c]
  have ht : tauCoeff q b a = ZMod.cast c := by rw [h₁, tauCoeff_mul_pow hq hb]
  rw [ht]

/-- If `q ^ (b - 1) ∣ a.val` and `a ≠ 0` in `ZMod (q ^ b)`, then `tauCoeff q b a ≠ 0`. -/
theorem tauCoeff_ne_zero_of_dvd_of_ne_zero {q b : ℕ} (hq : 0 < q) (hb : 1 ≤ b)
    {a : ZMod (q ^ b)} (hdvd : q ^ (b - 1) ∣ a.val) (ha : a ≠ 0) :
    tauCoeff q b a ≠ 0 := by
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero (q ^ b) := ⟨pow_ne_zero b hq.ne'⟩
  intro htau
  rw [tauCoeff_apply, CharP.cast_eq_zero_iff (ZMod q) q] at htau
  rcases htau with ⟨k, hk⟩
  have hval : a.val = q ^ b * k := by
    calc a.val = q ^ (b - 1) * (a.val / q ^ (b - 1)) := (Nat.mul_div_cancel' hdvd).symm
      _ = q ^ (b - 1) * (q * k) := by rw [hk]
      _ = (q ^ (b - 1) * q) * k := by ring
      _ = q ^ b * k := by rw [← pow_succ, Nat.sub_add_cancel hb]
  have ha_pos : 0 < a.val := Nat.pos_of_ne_zero fun h0 ↦ ha ((ZMod.val_eq_zero a).mp h0)
  have hqb_le : q ^ b ≤ a.val := Nat.le_of_dvd ha_pos ⟨k, hval⟩
  exact Nat.not_le_of_gt (ZMod.val_lt a) hqb_le

end ZMod

namespace Matrix

open scoped Matrix

universe u₁ u₂

/-! ### Part 2: Smith diagonal predicate and rectangular Smith normal form over `ZMod (q ^ b)` -/

/-- A rectangular matrix `D : Matrix M N R` is *Smith diagonal* if every row and every column
contains at most one nonzero entry. -/
def IsSmithDiagonal {M N R : Type*} [Zero R] (D : Matrix M N R) : Prop :=
  (∀ i j₁ j₂, D i j₁ ≠ 0 → D i j₂ ≠ 0 → j₁ = j₂) ∧
    (∀ i₁ i₂ j, D i₁ j ≠ 0 → D i₂ j ≠ 0 → i₁ = i₂)

/-- Definitional equation for `Matrix.IsSmithDiagonal`. -/
theorem isSmithDiagonal_def {M N R : Type*} [Zero R] (D : Matrix M N R) :
    IsSmithDiagonal D =
      ((∀ i j₁ j₂, D i j₁ ≠ 0 → D i j₂ ≠ 0 → j₁ = j₂) ∧
        (∀ i₁ i₂ j, D i₁ j ≠ 0 → D i₂ j ≠ 0 → i₁ = i₂)) := by
  rfl

/-- Equational characterization of `Matrix.IsSmithDiagonal`. -/
@[grind =]
theorem isSmithDiagonal_iff {M N R : Type*} [Zero R] {D : Matrix M N R} :
    IsSmithDiagonal D ↔
      (∀ i j₁ j₂, D i j₁ ≠ 0 → D i j₂ ≠ 0 → j₁ = j₂) ∧
        (∀ i₁ i₂ j, D i₁ j ≠ 0 → D i₂ j ≠ 0 → i₁ = i₂) := by
  rfl

/-- The zero matrix is Smith diagonal. -/
@[simp]
theorem isSmithDiagonal_zero {M N R : Type*} [Zero R] :
    IsSmithDiagonal (0 : Matrix M N R) := by
  rw [isSmithDiagonal_iff]
  exact ⟨fun _ _ _ h₁ _ ↦ absurd rfl h₁, fun _ _ _ h₁ _ ↦ absurd rfl h₁⟩

/-- Any square diagonal matrix `Matrix.diagonal d` is Smith diagonal. -/
@[simp]
theorem isSmithDiagonal_diagonal {M R : Type*} [DecidableEq M] [Zero R] (d : M → R) :
    IsSmithDiagonal (Matrix.diagonal d) := by
  rw [isSmithDiagonal_iff]
  refine ⟨fun i j₁ j₂ h₁ h₂ ↦ ?_, fun i₁ i₂ j h₁ h₂ ↦ ?_⟩
  · by_cases hj₁ : i = j₁ <;> by_cases hj₂ : i = j₂
    · exact hj₁.symm.trans hj₂
    · simp [hj₂] at h₂
    · simp [hj₁] at h₁
    · simp [hj₁] at h₁
  · by_cases hi₁ : i₁ = j <;> by_cases hi₂ : i₂ = j
    · exact hi₁.trans hi₂.symm
    · simp [hi₂] at h₂
    · simp [hi₁] at h₁
    · simp [hi₁] at h₁

/-- The identity matrix is Smith diagonal. -/
@[simp]
theorem isSmithDiagonal_one {M R : Type*} [DecidableEq M] [Zero R] [One R] :
    IsSmithDiagonal (1 : Matrix M M R) := by
  rw [← Matrix.diagonal_one]
  exact isSmithDiagonal_diagonal (fun _ ↦ 1)

/-- Transposition preserves `Matrix.IsSmithDiagonal`. -/
@[simp]
theorem isSmithDiagonal_transpose {M N R : Type*} [Zero R] {D : Matrix M N R} :
    IsSmithDiagonal Dᵀ ↔ IsSmithDiagonal D := by
  rw [isSmithDiagonal_iff, isSmithDiagonal_iff]
  constructor
  · rintro ⟨hcol, hrow⟩
    exact ⟨fun i j₁ j₂ h₁ h₂ ↦ hrow j₁ j₂ i h₁ h₂,
      fun i₁ i₂ j h₁ h₂ ↦ hcol j i₁ i₂ h₁ h₂⟩
  · rintro ⟨hrow, hcol⟩
    exact ⟨fun i j₁ j₂ h₁ h₂ ↦ hcol j₁ j₂ i h₁ h₂,
      fun i₁ i₂ j h₁ h₂ ↦ hrow j i₁ i₂ h₁ h₂⟩

private def gcdPow (q b : ℕ) (x : ZMod (q ^ b)) : ℕ :=
  Nat.gcd x.val (q ^ b)

private theorem natCast_gcdPow_eq_mul_gcdA {q b : ℕ} [NeZero (q ^ b)] (x : ZMod (q ^ b)) :
    ((gcdPow q b x : ℕ) : ZMod (q ^ b)) =
      x * (Nat.gcdA x.val (q ^ b) : ZMod (q ^ b)) := by
  have hbez := Nat.gcd_eq_gcd_ab x.val (q ^ b)
  have hcast : (((gcdPow q b x : ℕ) : ℤ) : ZMod (q ^ b)) =
      (((x.val : ℤ) * Nat.gcdA x.val (q ^ b) +
        (q ^ b : ℕ) * Nat.gcdB x.val (q ^ b) : ℤ) : ZMod (q ^ b)) :=
    congrArg (Int.cast : ℤ → ZMod (q ^ b)) hbez
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
    ZMod.natCast_self, zero_mul, add_zero] at hcast
  exact hcast

private theorem gcdPow_dvd_of_le {q b : ℕ} (hq : q.Prime)
    {x y : ZMod (q ^ b)} (hle : gcdPow q b x ≤ gcdPow q b y) :
    gcdPow q b x ∣ gcdPow q b y := by
  have hdx : gcdPow q b x ∣ q ^ b := Nat.gcd_dvd_right x.val (q ^ b)
  have hdy : gcdPow q b y ∣ q ^ b := Nat.gcd_dvd_right y.val (q ^ b)
  rw [Nat.dvd_prime_pow hq] at hdx hdy
  rcases hdx with ⟨i, _, hx⟩
  rcases hdy with ⟨j, _, hy⟩
  rw [hx, hy] at hle ⊢
  have hij : i ≤ j := (Nat.pow_le_pow_iff_right hq.one_lt).mp hle
  exact pow_dvd_pow q hij

private theorem dvd_of_gcdPow_le {q b : ℕ} (hq : q.Prime)
    {x y : ZMod (q ^ b)} (hle : gcdPow q b x ≤ gcdPow q b y) :
    x ∣ y := by
  have : NeZero (q ^ b) := ⟨pow_ne_zero b hq.ne_zero⟩
  have hdvd_gcd : gcdPow q b x ∣ gcdPow q b y := gcdPow_dvd_of_le hq hle
  have hdvd_y : gcdPow q b x ∣ y.val :=
    dvd_trans hdvd_gcd (Nat.gcd_dvd_left y.val (q ^ b))
  refine ⟨(Nat.gcdA x.val (q ^ b) : ZMod (q ^ b)) *
    ((y.val / gcdPow q b x : ℕ) : ZMod (q ^ b)), ?_⟩
  rw [← mul_assoc, ← natCast_gcdPow_eq_mul_gcdA]
  conv_lhs => rw [← ZMod.natCast_zmod_val y, ← Nat.mul_div_cancel' hdvd_y]
  push_cast
  rfl

private def rowElimMatrix {M R : Type*} [DecidableEq M] [Zero R] [One R] [Add R]
    (i₀ : M) (r : M → R) : Matrix M M R :=
  Matrix.of fun i k ↦ (if i = k then 1 else 0) + (if k = i₀ then r i else 0)

@[simp]
private theorem rowElimMatrix_apply {M R : Type*} [DecidableEq M] [Zero R] [One R] [Add R]
    (i₀ : M) (r : M → R) (i k : M) :
    rowElimMatrix i₀ r i k = (if i = k then 1 else 0) + (if k = i₀ then r i else 0) :=
  rfl

private theorem rowElimMatrix_zero {M R : Type*} [DecidableEq M] [AddMonoidWithOne R]
    (i₀ : M) :
    rowElimMatrix i₀ (0 : M → R) = 1 := by
  ext i k
  simp [Matrix.one_apply]

private theorem rowElimMatrix_mul {M R : Type*} [Fintype M] [DecidableEq M] [Semiring R]
    (i₀ : M) (r₁ r₂ : M → R) (h₂ : r₂ i₀ = 0) :
    rowElimMatrix i₀ r₁ * rowElimMatrix i₀ r₂ = rowElimMatrix i₀ (r₁ + r₂) := by
  ext i l
  rw [Matrix.mul_apply, rowElimMatrix_apply]
  simp only [rowElimMatrix_apply, add_mul, mul_add, Finset.sum_add_distrib, Pi.add_apply]
  have h1 : (∑ k : M, (if i = k then (1 : R) else 0) * (if k = l then 1 else 0)) =
      if i = l then 1 else 0 := by
    simp
  have h2 : (∑ k : M, (if i = k then (1 : R) else 0) * (if l = i₀ then r₂ k else 0)) =
      if l = i₀ then r₂ i else 0 := by
    simp
  have h3 : (∑ k : M, (if k = i₀ then r₁ i else 0) * (if k = l then (1 : R) else 0)) =
      if l = i₀ then r₁ i else 0 := by
    by_cases hl : l = i₀
    · subst hl; simp
    · simp only [hl, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k = i₀
      · subst hk; simp [Ne.symm hl]
      · simp [hk]
  have h4 :
      (∑ k : M, (if k = i₀ then r₁ i else (0 : R)) * (if l = i₀ then r₂ k else 0)) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k = i₀
    · subst hk; simp [h₂]
    · simp [hk]
  rw [h1, h2, h3, h4, add_zero]
  by_cases hl : l = i₀
  · subst hl; simp [add_assoc]
  · simp [hl]

private def rowElimUnit {M R : Type*} [Fintype M] [DecidableEq M] [Ring R]
    (i₀ : M) (r : M → R) (hr : r i₀ = 0) : (Matrix M M R)ˣ where
  val := rowElimMatrix i₀ r
  inv := rowElimMatrix i₀ (-r)
  val_inv := by
    rw [rowElimMatrix_mul i₀ r (-r) (by simp [hr]), add_neg_cancel, rowElimMatrix_zero]
  inv_val := by
    rw [rowElimMatrix_mul i₀ (-r) r hr, neg_add_cancel, rowElimMatrix_zero]

private theorem rowElimMatrix_mul_apply {M N R : Type*} [Fintype M] [DecidableEq M] [Semiring R]
    (i₀ : M) (r : M → R) (X : Matrix M N R) (i : M) (j : N) :
    (rowElimMatrix i₀ r * X) i j = X i j + r i * X i₀ j := by
  rw [Matrix.mul_apply]
  simp [rowElimMatrix_apply, add_mul, Finset.sum_add_distrib]

private def colElimMatrix {N R : Type*} [DecidableEq N] [Zero R] [One R] [Add R]
    (j₀ : N) (c : N → R) : Matrix N N R :=
  Matrix.of fun k j ↦ (if k = j then 1 else 0) + (if k = j₀ then c j else 0)

@[simp]
private theorem colElimMatrix_apply {N R : Type*} [DecidableEq N] [Zero R] [One R] [Add R]
    (j₀ : N) (c : N → R) (k j : N) :
    colElimMatrix j₀ c k j = (if k = j then 1 else 0) + (if k = j₀ then c j else 0) :=
  rfl

private theorem colElimMatrix_zero {N R : Type*} [DecidableEq N] [AddMonoidWithOne R]
    (j₀ : N) :
    colElimMatrix j₀ (0 : N → R) = 1 := by
  ext k j
  simp [Matrix.one_apply]

private theorem colElimMatrix_mul {N R : Type*} [Fintype N] [DecidableEq N] [Semiring R]
    (j₀ : N) (c₁ c₂ : N → R) (h₁ : c₁ j₀ = 0) :
    colElimMatrix j₀ c₁ * colElimMatrix j₀ c₂ = colElimMatrix j₀ (c₁ + c₂) := by
  ext k l
  rw [Matrix.mul_apply, colElimMatrix_apply]
  simp only [colElimMatrix_apply, add_mul, mul_add, Finset.sum_add_distrib, Pi.add_apply]
  have h1 : (∑ j : N, (if k = j then (1 : R) else 0) * (if j = l then 1 else 0)) =
      if k = l then 1 else 0 := by
    simp
  have h2 : (∑ j : N, (if k = j then (1 : R) else 0) * (if j = j₀ then c₂ l else 0)) =
      if k = j₀ then c₂ l else 0 := by
    simp
  have h3 : (∑ j : N, (if k = j₀ then c₁ j else 0) * (if j = l then (1 : R) else 0)) =
      if k = j₀ then c₁ l else 0 := by
    simp
  have h4 :
      (∑ j : N, (if k = j₀ then c₁ j else (0 : R)) * (if j = j₀ then c₂ l else 0)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j = j₀
    · subst hj; simp [h₁]
    · simp [hj]
  rw [h1, h2, h3, h4, add_zero]
  by_cases hk : k = j₀
  · subst hk; simp [add_assoc]
  · simp [hk]

private def colElimUnit {N R : Type*} [Fintype N] [DecidableEq N] [Ring R]
    (j₀ : N) (c : N → R) (hc : c j₀ = 0) : (Matrix N N R)ˣ where
  val := colElimMatrix j₀ c
  inv := colElimMatrix j₀ (-c)
  val_inv := by
    rw [colElimMatrix_mul j₀ c (-c) hc, add_neg_cancel, colElimMatrix_zero]
  inv_val := by
    rw [colElimMatrix_mul j₀ (-c) c (by simp [hc]), neg_add_cancel, colElimMatrix_zero]

private theorem mul_colElimMatrix_apply {M N R : Type*} [Fintype N] [DecidableEq N] [Semiring R]
    (X : Matrix M N R) (j₀ : N) (c : N → R) (i : M) (j : N) :
    (X * colElimMatrix j₀ c) i j = X i j + X i j₀ * c j := by
  rw [Matrix.mul_apply]
  simp [colElimMatrix_apply, mul_add, Finset.sum_add_distrib]

private def liftSubMatrix {M N R : Type*} [DecidableEq M] [DecidableEq N] [Zero R]
    (i₀ : M) (j₀ : N) (v : R)
    (D' : Matrix {i : M // i ≠ i₀} {j : N // j ≠ j₀} R) : Matrix M N R :=
  Matrix.of fun i j ↦
    if hi : i = i₀ then
      if j = j₀ then v else 0
    else if hj : j = j₀ then
      0
    else
      D' ⟨i, hi⟩ ⟨j, hj⟩

@[simp]
private theorem liftSubMatrix_apply {M N R : Type*} [DecidableEq M] [DecidableEq N] [Zero R]
    (i₀ : M) (j₀ : N) (v : R)
    (D' : Matrix {i : M // i ≠ i₀} {j : N // j ≠ j₀} R) (i : M) (j : N) :
    liftSubMatrix i₀ j₀ v D' i j =
      if hi : i = i₀ then
        if j = j₀ then v else 0
      else if hj : j = j₀ then
        0
      else
        D' ⟨i, hi⟩ ⟨j, hj⟩ :=
  rfl

private theorem liftSubMatrix_one {M R : Type*} [DecidableEq M] [Zero R] [One R] (i₀ : M) :
    liftSubMatrix i₀ i₀ (1 : R) (1 : Matrix {i : M // i ≠ i₀} {i : M // i ≠ i₀} R) = 1 := by
  ext i k
  rw [liftSubMatrix_apply, Matrix.one_apply]
  by_cases hi : i = i₀
  · subst hi
    by_cases hk : i = k <;> simp [hk, eq_comm]
  · by_cases hk : k = i₀
    · subst hk; simp [hi]
    · simp [hi, hk, Matrix.one_apply, Subtype.ext_iff]

private theorem liftSubMatrix_mul {M N P R : Type*}
    [DecidableEq M] [Fintype N] [DecidableEq N] [DecidableEq P] [Semiring R]
    (i₀ : M) (j₀ : N) (k₀ : P) (v w : R)
    (A : Matrix {i : M // i ≠ i₀} {j : N // j ≠ j₀} R)
    (B : Matrix {j : N // j ≠ j₀} {k : P // k ≠ k₀} R) :
    liftSubMatrix i₀ j₀ v A * liftSubMatrix j₀ k₀ w B =
      liftSubMatrix i₀ k₀ (v * w) (A * B) := by
  ext i k
  rw [Matrix.mul_apply, liftSubMatrix_apply,
    ← Finset.insert_erase (Finset.mem_univ j₀),
    Finset.sum_insert (Finset.notMem_erase j₀ Finset.univ)]
  by_cases hi : i = i₀
  · subst hi
    simp only [liftSubMatrix_apply, ↓reduceDIte, ↓reduceIte]
    have hz : (∑ x ∈ Finset.univ.erase j₀,
        (if x = j₀ then v else 0) *
          if hx : x = j₀ then if k = k₀ then w else 0
          else if hk : k = k₀ then 0 else B ⟨x, hx⟩ ⟨k, hk⟩) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      simp [Finset.ne_of_mem_erase hx]
    rw [hz, add_zero]
    by_cases hk : k = k₀ <;> simp [hk]
  · simp only [liftSubMatrix_apply, hi, ↓reduceDIte, zero_mul, zero_add]
    by_cases hk : k = k₀
    · subst hk
      simp only [↓reduceDIte]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      simp [Finset.ne_of_mem_erase hx]
    · simp only [hk, ↓reduceDIte]
      rw [Matrix.mul_apply]
      refine Finset.sum_bij (fun x hx ↦ ⟨x, (Finset.mem_erase.mp hx).1⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun x _ ↦ ⟨x.val, Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ _⟩, rfl⟩)
        fun x hx ↦ ?_
      simp [Finset.ne_of_mem_erase hx]

private def liftSubUnit {M R : Type*} [Fintype M] [DecidableEq M] [Semiring R]
    (i₀ : M) (A : (Matrix {i : M // i ≠ i₀} {i : M // i ≠ i₀} R)ˣ) : (Matrix M M R)ˣ where
  val := liftSubMatrix i₀ i₀ 1 A.val
  inv := liftSubMatrix i₀ i₀ 1 A.inv
  val_inv := by rw [liftSubMatrix_mul, A.val_inv, one_mul, liftSubMatrix_one]
  inv_val := by rw [liftSubMatrix_mul, A.inv_val, one_mul, liftSubMatrix_one]

private theorem isSmithDiagonal_liftSubMatrix {M N R : Type*}
    [DecidableEq M] [DecidableEq N] [Zero R] (i₀ : M) (j₀ : N) (v : R)
    {D' : Matrix {i : M // i ≠ i₀} {j : N // j ≠ j₀} R} (hD' : IsSmithDiagonal D') :
    IsSmithDiagonal (liftSubMatrix i₀ j₀ v D') := by
  rw [isSmithDiagonal_iff] at hD' ⊢
  constructor
  · intro i j₁ j₂ h₁ h₂
    simp only [liftSubMatrix_apply] at h₁ h₂
    by_cases hi : i = i₀
    · subst hi
      by_cases hj₁ : j₁ = j₀ <;> by_cases hj₂ : j₂ = j₀ <;> simp_all
    · by_cases hj₁ : j₁ = j₀ <;> by_cases hj₂ : j₂ = j₀
      · subst hj₁ hj₂; rfl
      · simp [hi, hj₁] at h₁
      · simp [hi, hj₂] at h₂
      · simp only [hi, hj₁, hj₂, ↓reduceDIte] at h₁ h₂
        exact congrArg Subtype.val (hD'.1 ⟨i, hi⟩ ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ h₁ h₂)
  · intro i₁ i₂ j h₁ h₂
    simp only [liftSubMatrix_apply] at h₁ h₂
    by_cases hj : j = j₀
    · subst hj
      by_cases hi₁ : i₁ = i₀ <;> by_cases hi₂ : i₂ = i₀ <;> simp_all
    · by_cases hi₁ : i₁ = i₀ <;> by_cases hi₂ : i₂ = i₀
      · subst hi₁ hi₂; rfl
      · simp [hi₁, hj] at h₁
      · simp [hi₂, hj] at h₂
      · simp only [hi₁, hi₂, hj, ↓reduceDIte] at h₁ h₂
        exact congrArg Subtype.val (hD'.2 ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ ⟨j, hj⟩ h₁ h₂)

private theorem exists_smith_normal_form_zmod_pow_aux {q b : ℕ} (hq : q.Prime) :
    ∀ (k : ℕ) {M : Type u₁} {N : Type u₂}
      [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N],
      Fintype.card N = k → ∀ (X : Matrix M N (ZMod (q ^ b))),
      ∃ (A : (Matrix M M (ZMod (q ^ b)))ˣ)
        (B : (Matrix N N (ZMod (q ^ b)))ˣ)
        (D : Matrix M N (ZMod (q ^ b)))
        (S : Finset M),
        S.card ≤ k ∧
        IsSmithDiagonal D ∧
        (∀ i ∉ S, ∀ j : N, D i j = 0) ∧
        X = A.val * D * B.val
  | 0, M, N, _, _, _, _, hk, X => by
    have : IsEmpty N := Fintype.card_eq_zero_iff.mp hk
    refine ⟨1, 1, 0, ∅, by simp, isSmithDiagonal_zero, ?_, ?_⟩
    · intro _ _ j; exact isEmptyElim j
    · ext i j; exact isEmptyElim j
  | k + 1, M, N, _, _, _, _, hk, X => by
    classical
    by_cases hM : Nonempty M
    · -- Step 1: Select a pivot `(i₀, j₀)` minimizing `gcdPow q b (X i j)` so `X i₀ j₀` divides
      -- every entry of `X`, and clear row `i₀` and column `j₀` via elementary elimination units.
      have : Nonempty N := Fintype.card_pos_iff.mp (by omega)
      have huniv : (Finset.univ : Finset (M × N)).Nonempty := Finset.univ_nonempty
      rcases Finset.exists_min_image Finset.univ
        (fun p : M × N ↦ gcdPow q b (X p.1 p.2)) huniv with ⟨⟨i₀, j₀⟩, _, hmin⟩
      have hdvd_all : ∀ (i : M) (j : N), X i₀ j₀ ∣ X i j := fun i j ↦
        dvd_of_gcdPow_le hq (hmin (i, j) (Finset.mem_univ _))
      have hr_ex : ∀ i : M, ∃ r : ZMod (q ^ b),
          (i = i₀ → r = 0) ∧ (i ≠ i₀ → X i j₀ = r * X i₀ j₀) := by
        intro i
        by_cases hi : i = i₀
        · exact ⟨0, fun _ ↦ rfl, fun hne ↦ False.elim (hne hi)⟩
        · rcases hdvd_all i j₀ with ⟨r, hr⟩
          exact ⟨r, fun heq ↦ False.elim (hi heq), fun _ ↦ by rw [hr, mul_comm]⟩
      choose r hr₀ hr_eq using hr_ex
      have hc_ex : ∀ j : N, ∃ c : ZMod (q ^ b),
          (j = j₀ → c = 0) ∧ (j ≠ j₀ → X i₀ j = X i₀ j₀ * c) := by
        intro j
        by_cases hj : j = j₀
        · exact ⟨0, fun _ ↦ rfl, fun hne ↦ False.elim (hne hj)⟩
        · rcases hdvd_all i₀ j with ⟨c, hc⟩
          exact ⟨c, fun heq ↦ False.elim (hj heq), fun _ ↦ hc⟩
      choose c hc₀ hc_eq using hc_ex
      let Ur := rowElimUnit i₀ r (hr₀ i₀ rfl)
      let Uc := colElimUnit j₀ c (hc₀ j₀ rfl)
      let X₁ : Matrix M N (ZMod (q ^ b)) := Ur.inv * X * Uc.inv
      have hX₁_i₀_j₀ : X₁ i₀ j₀ = X i₀ j₀ := by
        dsimp only [X₁, Ur, Uc, rowElimUnit, colElimUnit]
        rw [mul_colElimMatrix_apply, rowElimMatrix_mul_apply]
        simp [hr₀ i₀ rfl, hc₀ j₀ rfl]
      have hX₁_row : ∀ j ≠ j₀, X₁ i₀ j = 0 := by
        intro j hj
        dsimp only [X₁, Ur, Uc, rowElimUnit, colElimUnit]
        rw [mul_colElimMatrix_apply, rowElimMatrix_mul_apply, rowElimMatrix_mul_apply]
        simp [hr₀ i₀ rfl, hc_eq j hj]
      have hX₁_col : ∀ i ≠ i₀, X₁ i j₀ = 0 := by
        intro i hi
        dsimp only [X₁, Ur, Uc, rowElimUnit, colElimUnit]
        rw [mul_colElimMatrix_apply, rowElimMatrix_mul_apply]
        simp [hc₀ j₀ rfl, hr_eq i hi]
      -- Step 2: Apply the induction hypothesis to the complementary submatrix `X'` on `M' × N'`.
      let M' := {i : M // i ≠ i₀}
      let N' := {j : N // j ≠ j₀}
      have hcardN' : Fintype.card N' = k := by
        rw [Fintype.card_subtype_compl, hk, Fintype.card_unique, Nat.add_sub_cancel]
      let X' : Matrix M' N' (ZMod (q ^ b)) := Matrix.of fun i' j' ↦ X₁ i'.val j'.val
      rcases exists_smith_normal_form_zmod_pow_aux hq k hcardN' X' with
        ⟨A', B', D', S', hS'_card, hD'_diag, hD'_supp, hX'_eq⟩
      -- Step 3: Lift `(A', B', D', S')` back to `M × N` and compose with `Ur` and `Uc`.
      let A_lift := liftSubUnit i₀ A'
      let B_lift := liftSubUnit j₀ B'
      let D : Matrix M N (ZMod (q ^ b)) := liftSubMatrix i₀ j₀ (X i₀ j₀) D'
      let S : Finset M := insert i₀ (S'.image Subtype.val)
      have hS_card : S.card ≤ k + 1 := by
        calc S.card ≤ (S'.image Subtype.val).card + 1 := Finset.card_insert_le _ _
          _ ≤ S'.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ ≤ k + 1 := Nat.add_le_add_right hS'_card 1
      have hD_diag : IsSmithDiagonal D := isSmithDiagonal_liftSubMatrix i₀ j₀ (X i₀ j₀) hD'_diag
      have hD_supp : ∀ i ∉ S, ∀ j : N, D i j = 0 := by
        intro i hiS j
        have hi₀ : i ≠ i₀ := fun heq ↦ hiS (heq ▸ Finset.mem_insert_self i₀ _)
        have hiS' : (⟨i, hi₀⟩ : M') ∉ S' := fun hm ↦
          hiS (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Subtype.val hm))
        simp only [D, liftSubMatrix_apply]
        by_cases hj : j = j₀
        · simp [hi₀, hj]
        · simp [hi₀, hj, hD'_supp ⟨i, hi₀⟩ hiS' ⟨j, hj⟩]
      have hX₁_eq : X₁ = A_lift.val * D * B_lift.val := by
        dsimp only [A_lift, B_lift, liftSubUnit, D]
        rw [liftSubMatrix_mul, liftSubMatrix_mul, one_mul, mul_one, ← hX'_eq]
        ext i j
        rw [liftSubMatrix_apply]
        by_cases hi : i = i₀
        · subst hi
          by_cases hj : j = j₀
          · subst hj; simp [hX₁_i₀_j₀]
          · simp [hj, hX₁_row j hj]
        · by_cases hj : j = j₀
          · subst hj; simp [hi, hX₁_col i hi]
          · simp [hi, hj, X']
      refine ⟨Ur * A_lift, B_lift * Uc, D, S, hS_card, hD_diag, hD_supp, ?_⟩
      calc X = Ur.val * (Ur.inv * X * Uc.inv) * Uc.val := by
            simp [Matrix.mul_assoc]
        _ = Ur.val * (A_lift.val * D * B_lift.val) * Uc.val := by rw [← hX₁_eq]
        _ = (Ur * A_lift).val * D * (B_lift * Uc).val := by
            simp [Matrix.mul_assoc]
    · have : IsEmpty M := not_nonempty_iff.mp hM
      refine ⟨1, 1, 0, ∅, by simp, isSmithDiagonal_zero, ?_, ?_⟩
      · intro i; exact isEmptyElim i
      · ext i; exact isEmptyElim i

/-- **Smith Normal Form over `ZMod (q ^ b)`**: for prime `q`, every finite matrix
`X : Matrix M N (ZMod (q ^ b))` factors as `X = A.val * D * B.val` with invertible `A, B` and a
Smith diagonal matrix `D` whose nonzero entries lie in a row subset `S` of cardinality at most
`Fintype.card N`. -/
theorem exists_smith_normal_form_zmod_pow {q b : ℕ} (hq : q.Prime)
    {M : Type u₁} {N : Type u₂} [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    (X : Matrix M N (ZMod (q ^ b))) :
    ∃ (A : (Matrix M M (ZMod (q ^ b)))ˣ)
      (B : (Matrix N N (ZMod (q ^ b)))ˣ)
      (D : Matrix M N (ZMod (q ^ b)))
      (S : Finset M),
      S.card ≤ Fintype.card N ∧
      IsSmithDiagonal D ∧
      (∀ i ∉ S, ∀ j : N, D i j = 0) ∧
      X = A.val * D * B.val :=
  exists_smith_normal_form_zmod_pow_aux hq (Fintype.card N) rfl X

/-- **Rank bound for `tauCoeff` of matrix products over `ZMod (q ^ b)`**: if `q` is prime,
`1 ≤ b`, and every entry `(X * Y) i j` lies in the ideal `((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) * R`,
then the `ZMod q`-matrix `Matrix.of fun i j ↦ ZMod.tauCoeff q b ((X * Y) i j)` has rank at most
`n`. -/
theorem rank_tauCoeff_mul_le {q b n : ℕ} (hq : q.Prime) (hb : 1 ≤ b)
    {M N : Type*} [Finite M] [Finite N]
    (X : Matrix M (Fin n) (ZMod (q ^ b)))
    (Y : Matrix (Fin n) N (ZMod (q ^ b)))
    (hXY : ∀ (i : M) (j : N), ((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) ∣ (X * Y) i j) :
    (Matrix.of fun (i : M) (j : N) ↦ ZMod.tauCoeff q b ((X * Y) i j)).rank ≤ n := by
  classical
  -- Step 1: Factor `X = A * D * B` over `ZMod (q ^ b)` with `D` supported on `S` (`S.card ≤ n`),
  -- and set `Z = D * (B * Y) = A⁻¹ * (X * Y)`.
  cases nonempty_fintype M
  have : Fact q.Prime := ⟨hq⟩
  rcases exists_smith_normal_form_zmod_pow hq X with
    ⟨A, B, D, S, hS_card, _, hD_supp, hX_eq⟩
  rw [Fintype.card_fin] at hS_card
  let Z : Matrix M N (ZMod (q ^ b)) := D * (B.val * Y)
  have hXY_eq_AZ : X * Y = A.val * Z := by
    dsimp only [Z]
    rw [hX_eq]
    simp [Matrix.mul_assoc]
  have hZ_eq : Z = A.inv * (X * Y) := by
    rw [hXY_eq_AZ, ← Matrix.mul_assoc, A.inv_val, Matrix.one_mul]
  -- Step 2: Check `Z i j ∈ q ^ (b - 1) * ZMod (q ^ b)` and factor `L = A_bar * L'` over `ZMod q`.
  have hZ_dvd : ∀ (i : M) (j : N), q ^ (b - 1) ∣ (Z i j).val := by
    intro i j
    have hZ_ideal : ((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) ∣ Z i j := by
      rw [hZ_eq, Matrix.mul_apply]
      exact Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_right (hXY k j) (A.inv i k)
    exact (ZMod.natCast_pow_sub_one_dvd_iff_dvd_val hq.pos hb).mp hZ_ideal
  let L' : Matrix M N (ZMod q) := Matrix.of fun i j ↦ ZMod.tauCoeff q b (Z i j)
  let A_bar : Matrix M M (ZMod q) := Matrix.of fun i k ↦ ZMod.cast (A.val i k)
  let L : Matrix M N (ZMod q) := Matrix.of fun i j ↦ ZMod.tauCoeff q b ((X * Y) i j)
  have hL_eq : L = A_bar * L' := by
    ext i j
    dsimp only [L, A_bar, L', Matrix.of_apply]
    rw [hXY_eq_AZ, Matrix.mul_apply, Matrix.mul_apply]
    have hsum := (ZMod.tauCoeff_sum_of_dvd hq.pos hb Finset.univ
      (fun k : M ↦ A.val i k * Z k j)
      (fun k _ ↦ (ZMod.tauCoeff_mul_of_dvd hq.pos hb (A.val i k) (hZ_dvd k j)).1)).2
    rw [hsum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact (ZMod.tauCoeff_mul_of_dvd hq.pos hb (A.val i k) (hZ_dvd k j)).2
  -- Step 3: Bound `L.rank ≤ L'.rank ≤ S.card ≤ n` via row support of `L'` inside `S`.
  have hL'_supp : Function.support L'.row ⊆ (S : Set M) := by
    intro i hi
    rw [Function.mem_support] at hi
    by_contra hiS
    apply hi
    ext j
    have hZ0 : Z i j = 0 := by
      dsimp only [Z]
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [hD_supp i hiS k, zero_mul]
    simp [L', Matrix.row_apply, hZ0]
  calc L.rank = (A_bar * L').rank := by rw [hL_eq]
    _ ≤ L'.rank := Matrix.rank_mul_le_right A_bar L'
    _ ≤ S.card := Matrix.rank_le_card_of_support_subset L' S hL'_supp
    _ ≤ n := hS_card

/-- Corollary of `Matrix.rank_tauCoeff_mul_le` phrased via natural-number `.val` divisibility
`q ^ (b - 1) ∣ ((X * Y) i j).val`. -/
theorem rank_tauCoeff_mul_le_of_dvd_val {q b n : ℕ} (hq : q.Prime) (hb : 1 ≤ b)
    {M N : Type*} [Finite M] [Finite N]
    (X : Matrix M (Fin n) (ZMod (q ^ b)))
    (Y : Matrix (Fin n) N (ZMod (q ^ b)))
    (hXY : ∀ (i : M) (j : N), q ^ (b - 1) ∣ ((X * Y) i j).val) :
    (Matrix.of fun (i : M) (j : N) ↦ ZMod.tauCoeff q b ((X * Y) i j)).rank ≤ n :=
  rank_tauCoeff_mul_le hq hb X Y fun i j ↦
    (ZMod.natCast_pow_sub_one_dvd_iff_dvd_val hq.pos hb).mpr (hXY i j)

/-! ### Part 3: Concrete witnesses and sharpness counterexamples -/

private theorem tauCoeff_2_2_one : ZMod.tauCoeff 2 2 1 = 0 := by
  rw [ZMod.tauCoeff_apply]
  decide

private theorem tauCoeff_2_2_two : ZMod.tauCoeff 2 2 2 = 1 := by
  rw [ZMod.tauCoeff_apply]
  decide

private theorem tauCoeff_2_2_three : ZMod.tauCoeff 2 2 3 = 1 := by
  rw [ZMod.tauCoeff_apply]
  decide

/-- Concrete `2 × 2` witness over `ZMod 4` (`q = 2, b = 2, n = 1`): for `X = [[1], [2]]` and
`Y = [[2, 2]]`, every entry of `X * Y = [[2, 2], [0, 0]]` lies in `2 * ZMod 4`, and the extracted
`ZMod 2`-matrix has rank exactly `1`. -/
theorem rank_tauCoeff_mul_le_witness_fin2 :
    let X : Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 2)) := Matrix.of fun i _ ↦ if i = 0 then 1 else 2
    let Y : Matrix (Fin 1) (Fin 2) (ZMod (2 ^ 2)) := Matrix.of fun _ _ ↦ 2
    (∀ i j, ((2 ^ (2 - 1) : ℕ) : ZMod (2 ^ 2)) ∣ (X * Y) i j) ∧
      (Matrix.of fun i j ↦ ZMod.tauCoeff 2 2 ((X * Y) i j)).rank = 1 := by
  intro X Y
  have hXY : ∀ i j, ((2 ^ (2 - 1) : ℕ) : ZMod (2 ^ 2)) ∣ (X * Y) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [X, Y, Matrix.mul_apply]
  refine ⟨hXY, le_antisymm (rank_tauCoeff_mul_le Nat.prime_two (by decide : 1 ≤ 2) X Y hXY) ?_⟩
  let L : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    Matrix.of fun i j ↦ ZMod.tauCoeff 2 2 ((X * Y) i j)
  change 1 ≤ L.rank
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine (Matrix.le_rank_iff_exists_det_submatrix_ne_zero (A := L) (p := 1)).mpr ?_
  let e : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  refine ⟨e, e, ?_⟩
  have he0 : e 0 = 0 := rfl
  have h00 : L 0 0 = 1 := by
    dsimp [L]
    simp [X, Y, Matrix.mul_apply, tauCoeff_2_2_two]
  rw [Matrix.det_fin_one, Matrix.submatrix_apply, he0, h00]
  exact one_ne_zero

/-- Sharpness counterexample for the ideal-divisibility hypothesis in
`Matrix.rank_tauCoeff_mul_le`: over `ZMod 4` (`q = 2, b = 2, n = 1`), taking `X = [[1], [3]]`
and `Y = [[1, 2]]` produces `X * Y = [[1, 2], [3, 2]]`, whose `(0, 0)` entry fails divisibility by
`2` and whose `tauCoeff` image `[[0, 1], [1, 1]]` over `ZMod 2` has rank `2 > 1`. -/
theorem not_rank_tauCoeff_mul_le_without_dvd_witness :
    let X : Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 2)) := Matrix.of fun i _ ↦ if i = 0 then 1 else 3
    let Y : Matrix (Fin 1) (Fin 2) (ZMod (2 ^ 2)) := Matrix.of fun _ j ↦ if j = 0 then 1 else 2
    ¬ ((2 ^ (2 - 1) : ℕ) : ZMod (2 ^ 2)) ∣ (X * Y) 0 0 ∧
      1 < (Matrix.of fun i j ↦ ZMod.tauCoeff 2 2 ((X * Y) i j)).rank := by
  intro X Y
  have hndvd : ¬ ((2 ^ (2 - 1) : ℕ) : ZMod (2 ^ 2)) ∣ (X * Y) 0 0 := by
    rintro ⟨c, hc⟩
    have h00 : (X * Y) 0 0 = 1 := by simp [X, Y, Matrix.mul_apply]
    rw [h00] at hc
    fin_cases c <;> revert hc <;> decide
  refine ⟨hndvd, ?_⟩
  let L : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    Matrix.of fun i j ↦ ZMod.tauCoeff 2 2 ((X * Y) i j)
  change 1 < L.rank
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2le : 2 ≤ L.rank := by
    refine (Matrix.le_rank_iff_exists_det_submatrix_ne_zero (A := L) (p := 2)).mpr ?_
    refine ⟨Function.Embedding.refl (Fin 2), Function.Embedding.refl (Fin 2), ?_⟩
    have h32 : (3 : ZMod (2 ^ 2)) * 2 = 2 := by decide
    have h00 : L 0 0 = 0 := by
      dsimp [L]; simp [X, Y, Matrix.mul_apply, tauCoeff_2_2_one]
    have h01 : L 0 1 = 1 := by
      dsimp [L]; simp [X, Y, Matrix.mul_apply, tauCoeff_2_2_two]
    have h10 : L 1 0 = 1 := by
      dsimp [L]; simp [X, Y, Matrix.mul_apply, tauCoeff_2_2_three]
    have h11 : L 1 1 = 1 := by
      dsimp [L]; simp [X, Y, Matrix.mul_apply, h32, tauCoeff_2_2_two]
    simp [Matrix.det_fin_two, h00, h01, h10, h11]
  omega

/-- Negative witness for `Matrix.IsSmithDiagonal`: the upper triangular matrix
`[[1, 1], [0, 1]]` over `ZMod 4` is not Smith diagonal. -/
theorem not_isSmithDiagonal_witness_fin2 :
    ¬ IsSmithDiagonal
      (Matrix.of fun i j : Fin 2 ↦ if (i : ℕ) ≤ (j : ℕ) then (1 : ZMod 4) else 0) := by
  intro h
  rw [isSmithDiagonal_iff] at h
  have h01 := h.1 0 0 1 (by decide) (by decide)
  exact absurd h01 (by decide)

end Matrix
