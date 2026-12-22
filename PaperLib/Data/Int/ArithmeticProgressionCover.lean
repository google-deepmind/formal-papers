/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Data.Int.CoveringSystem
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Interval Coverage by Arithmetic Progressions and the Crittenden–Vanden Eynden Theorem

This module formalizes two-sided arithmetic progressions `a + dℤ` in `ℤ` (`Int.IsArithProg`),
their equivalence with integer congruence classes (`Int.CongruenceClass`), the Crittenden–Vanden
Eynden theorem under standard Lean axioms via the exponential shift-difference method of Balister,
Bollobás, Morris, Sahasrabudhe, and Tiba (2020), and the dyadic partial cover
(`Int.CongruenceClass.dyadicPartialCover`) witnessing sharpness of the interval length threshold
`2 ^ k` at `2 ^ k - 1`.

## Main definitions

* `Int.IsArithProg`: predicate characterizing two-sided (possibly degenerate) arithmetic
  progressions `A = {z : ℤ | ∃ t : ℤ, z = a + d * t}` in `ℤ`.
* `Int.CongruenceClass.dyadicPartialCover`: the `k` pairwise disjoint dyadic congruence classes
  `2 ^ s (mod 2 ^ (s + 1))` for `0 ≤ s < k`.

## Main results

* `Int.isArithProg_iff_exists_congruenceClass`, `Int.CongruenceClass.isArithProg_setOf_covers`,
  `Int.IsArithProg.exists_congruenceClass`: exact correspondence between arithmetic progressions in
  `ℤ` and covered sets of `Int.CongruenceClass`, together with `Int.IsArithProg.nonempty`,
  `Int.not_isArithProg_empty`, `Int.isArithProg_singleton`, and `Int.isArithProg_univ`.
* `Int.CongruenceClass.coversAllInt_of_covers_Ico`,
  `Int.CongruenceClass.coversAllInt_of_covers_Icc_one`,
  `Int.CongruenceClass.coversAllInt_iff_covers_Icc_one`: Crittenden–Vanden Eynden theorem for
  lists of `k` congruence classes covering `[a, a + 2 ^ k)` or `[1, 2 ^ k]`.
* `Int.iUnion_eq_univ_of_isArithProg_of_Icc_subset`, `Int.crittenden_vanden_eynden`,
  `Int.crittenden_vanden_eynden_finset`: set-theoretic formulations for `Finite`-indexed families,
  `Fin k`-indexed families, and `Finset (Set ℤ)` families of arithmetic progressions.
* `Int.CongruenceClass.pairwise_disjoint_dyadicPartialCover`,
  `Int.CongruenceClass.covers_dyadicPartialCover_of_Icc`,
  `Int.CongruenceClass.not_covers_zero_dyadicPartialCover`,
  `Int.CongruenceClass.not_coversAllInt_dyadicPartialCover`: pairwise disjointness, coverage of
  `[1, 2 ^ k - 1]`, omission of `0`, and sharpness of the `2 ^ k` bound.

## References

* R. B. Crittenden and C. L. Vanden Eynden, *A proof of a conjecture of Erdős*, Bull. Amer. Math.
  Soc. **75** (1969), 1326–1329, doi:10.1090/s0002-9904-1969-12412-2.
* R. B. Crittenden and C. L. Vanden Eynden, *Any $n$ arithmetic progressions covering the first
  $2^n$ integers cover all integers*, Proc. Amer. Math. Soc. **24** (1970), 475–481,
  doi:10.1090/s0002-9939-1970-0258719-2.
* P. Balister, B. Bollobás, R. Morris, J. Sahasrabudhe, and M. Tiba, *Covering intervals with
  arithmetic progressions*, Acta Math. Hungar. **161** (2020), no. 1, 197–200,
  doi:10.1007/s10474-019-00980-z.
* R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Problem Books in Mathematics,
  Springer, New York, 2004, doi:10.1007/978-0-387-26677-0.
* Rafael Miyazaki, Eion Mulrenin, Cosmin Pohoata, Michael Zheng, *Improved Ramsey bounds for
  generalized Schur equations*, arXiv:2605.15147 (2026) (source licensed under CC BY 4.0).

## Tags

arithmetic progression, covering system, Crittenden–Vanden Eynden theorem, congruence class,
dyadic partial cover
-/

public section

namespace Int

/-! ### Two-sided arithmetic progressions and congruence classes -/

/-- A subset `A : Set ℤ` is a two-sided (possibly degenerate) arithmetic progression if
`A = {z : ℤ | ∃ t : ℤ, z = a + d * t}` for some initial term `a : ℤ` and common difference
`d : ℤ` (allowing `d = 0`, which yields the singleton `{a}`). -/
@[expose] def IsArithProg (A : Set ℤ) : Prop :=
  ∃ a d : ℤ, A = {z : ℤ | ∃ t : ℤ, z = a + d * t}

/-- Definitional unfolding of `Int.IsArithProg`. -/
lemma isArithProg_def (A : Set ℤ) :
    IsArithProg A = (∃ a d : ℤ, A = {z : ℤ | ∃ t : ℤ, z = a + d * t}) := rfl

/-- Characterization of `Int.IsArithProg` by existence of base `a` and step `d`. -/
@[simp, grind =]
lemma isArithProg_iff {A : Set ℤ} :
    IsArithProg A ↔ ∃ a d : ℤ, A = {z : ℤ | ∃ t : ℤ, z = a + d * t} := Iff.rfl

/-- Every arithmetic progression in `ℤ` is nonempty, containing its initial term `a` at
`t = 0`. -/
theorem IsArithProg.nonempty {A : Set ℤ} (hA : IsArithProg A) : A.Nonempty := by
  rcases isArithProg_iff.mp hA with ⟨a, d, rfl⟩
  exact ⟨a, 0, by ring⟩

/-- The empty set of integers is not an arithmetic progression. -/
theorem not_isArithProg_empty : ¬ IsArithProg (∅ : Set ℤ) :=
  fun h ↦ Set.not_nonempty_empty h.nonempty

/-- Every singleton `{a}` in `ℤ` is a degenerate arithmetic progression with step `d = 0`. -/
theorem isArithProg_singleton (a : ℤ) : IsArithProg {a} :=
  isArithProg_iff.mpr ⟨a, 0, by ext z; simp⟩

/-- The full integer ring `Set.univ : Set ℤ` is an arithmetic progression (`a = 0`, `d = 1`). -/
theorem isArithProg_univ : IsArithProg Set.univ :=
  isArithProg_iff.mpr ⟨0, 1, by ext z; simp⟩

/-- The set of integers covered by any congruence class `c : Int.CongruenceClass` is an
arithmetic progression with initial term `c.residue` and step `(c.modulus : ℤ)`. -/
theorem CongruenceClass.isArithProg_setOf_covers (c : CongruenceClass) :
    IsArithProg {z : ℤ | c.Covers z} := by
  refine isArithProg_iff.mpr ⟨c.residue, (c.modulus : ℤ), Set.ext fun z ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, CongruenceClass.covers_iff]
  rw [Int.modEq_comm, Int.modEq_iff_dvd]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, by linarith⟩, fun ⟨t, h⟩ ↦ ⟨t, by linarith⟩⟩

/-- Every arithmetic progression `A` in `ℤ` is the covered set of an `Int.CongruenceClass`,
namely `⟨a, d.natAbs⟩` for `A = a + dℤ` (including the degenerate case `d = 0`). -/
theorem IsArithProg.exists_congruenceClass {A : Set ℤ} (hA : IsArithProg A) :
    ∃ c : CongruenceClass, A = {z : ℤ | c.Covers z} := by
  rcases isArithProg_iff.mp hA with ⟨a, d, rfl⟩
  refine ⟨⟨a, d.natAbs⟩, Set.ext fun z ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, CongruenceClass.covers_iff]
  rw [Int.modEq_comm, Int.modEq_iff_dvd, Int.natAbs_dvd]
  exact ⟨fun ⟨t, h⟩ ↦ ⟨t, by linarith⟩, fun ⟨t, ht⟩ ↦ ⟨t, by linarith⟩⟩

/-- A subset `A : Set ℤ` is an arithmetic progression if and only if it is the covered set of
some `Int.CongruenceClass`. -/
theorem isArithProg_iff_exists_congruenceClass {A : Set ℤ} :
    IsArithProg A ↔ ∃ c : CongruenceClass, A = {z : ℤ | c.Covers z} :=
  ⟨IsArithProg.exists_congruenceClass, fun ⟨c, hc⟩ ↦ hc ▸ c.isArithProg_setOf_covers⟩

namespace CongruenceClass

/-! ### Shift-difference operators and the Crittenden–Vanden Eynden theorem -/

private def shiftDiff (α : ℂ) (g : ℤ → ℂ) : ℤ → ℂ :=
  fun z ↦ g (z + 1) - α * g z

private def iterShiftDiff : List ℂ → (ℤ → ℂ) → (ℤ → ℂ)
  | [], g => g
  | α :: L, g => iterShiftDiff L (shiftDiff α g)

private lemma iterShiftDiff_sum {ι : Type*} (L : List ℂ) (s : Finset ι) (h : ι → ℤ → ℂ)
    (z : ℤ) :
    iterShiftDiff L (fun w ↦ ∑ j ∈ s, h j w) z = ∑ j ∈ s, iterShiftDiff L (h j) z := by
  induction L generalizing h with
  | nil => rfl
  | cons α L' ih =>
    have hstep : shiftDiff α (fun w ↦ ∑ j ∈ s, h j w) =
        fun w ↦ ∑ j ∈ s, shiftDiff α (h j) w := by
      funext w
      simp only [shiftDiff, Finset.mul_sum, ← Finset.sum_sub_distrib]
    change iterShiftDiff L' (shiftDiff α (fun w ↦ ∑ j ∈ s, h j w)) z = _
    rw [hstep]
    exact ih (fun j ↦ shiftDiff α (h j))

private lemma iterShiftDiff_mul_zpow (L : List ℂ) (c : ℂ) {β : ℂ} (hβ : β ≠ 0) (z : ℤ) :
    iterShiftDiff L (fun w ↦ c * β ^ w) z =
      (c * (L.map fun α ↦ β - α).prod) * β ^ z := by
  induction L generalizing c with
  | nil => simp [iterShiftDiff]
  | cons α L' ih =>
    have hstep : shiftDiff α (fun w ↦ c * β ^ w) = fun w ↦ (c * (β - α)) * β ^ w := by
      funext w
      simp only [shiftDiff, zpow_add_one₀ hβ]
      ring
    change iterShiftDiff L' (shiftDiff α (fun w ↦ c * β ^ w)) z = _
    rw [hstep, ih (c * (β - α)), List.map_cons, List.prod_cons]
    ring

private lemma iterShiftDiff_mul_zpow_eq_zero_of_mem {L : List ℂ} (c : ℂ) {β : ℂ} (hβ : β ≠ 0)
    (hmem : β ∈ L) (z : ℤ) :
    iterShiftDiff L (fun w ↦ c * β ^ w) z = 0 := by
  rw [iterShiftDiff_mul_zpow L c hβ z]
  have hprod : (L.map fun α ↦ β - α).prod = 0 :=
    List.prod_eq_zero (List.mem_map.mpr ⟨β, hmem, sub_self β⟩)
  rw [hprod, mul_zero, zero_mul]

private lemma eq_zero_of_iterShiftDiff_eq_zero {L : List ℂ} {g : ℤ → ℂ}
    (hL : ∀ α ∈ L, α ≠ 0) (hdiff : ∀ z : ℤ, iterShiftDiff L g z = 0) (a : ℤ)
    (hinit : ∀ z : ℤ, a ≤ z → z < a + (L.length : ℤ) → g z = 0) :
    ∀ z : ℤ, g z = 0 := by
  induction L generalizing g with
  | nil => exact hdiff
  | cons α L' ih =>
    have hα : α ≠ 0 := hL α List.mem_cons_self
    have hL' : ∀ α' ∈ L', α' ≠ 0 := fun α' h ↦ hL α' (List.mem_cons_of_mem α h)
    have hg'_init : ∀ z : ℤ, a ≤ z → z < a + (L'.length : ℤ) → shiftDiff α g z = 0 := by
      intro z hz1 hz2
      have hlen : ((α :: L').length : ℤ) = (L'.length : ℤ) + 1 := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      have hz0 : g z = 0 := hinit z hz1 (by linarith)
      have hz1' : g (z + 1) = 0 := hinit (z + 1) (by omega) (by linarith)
      simp only [shiftDiff, hz0, hz1', mul_zero, sub_zero]
    have hrec : ∀ z : ℤ, g (z + 1) = α * g z :=
      fun z ↦ sub_eq_zero.mp (ih hL' hdiff hg'_init z)
    have hga : g a = 0 :=
      hinit a le_rfl (by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; omega)
    have hfwd : ∀ n : ℕ, g (a + (n : ℤ)) = 0 := fun n ↦ by
      induction n with
      | zero => simpa only [Nat.cast_zero, add_zero] using hga
      | succ n ihn =>
        have heq : a + ((n + 1 : ℕ) : ℤ) = (a + (n : ℤ)) + 1 := by push_cast; ring
        rw [heq, hrec, ihn, mul_zero]
    have hbwd : ∀ n : ℕ, g (a - (n : ℤ)) = 0 := fun n ↦ by
      induction n with
      | zero => simpa only [Nat.cast_zero, sub_zero] using hga
      | succ n ihn =>
        have heq : (a - ((n + 1 : ℕ) : ℤ)) + 1 = a - (n : ℤ) := by push_cast; ring
        have hmul : α * g (a - ((n + 1 : ℕ) : ℤ)) = 0 := by rw [← hrec, heq, ihn]
        exact (mul_eq_zero.mp hmul).resolve_left hα
    intro z
    by_cases hz : a ≤ z
    · exact (show z = a + ((z - a).toNat : ℤ) by omega) ▸ hfwd (z - a).toNat
    · exact (show z = a - ((a - z).toNat : ℤ) by omega) ▸ hbwd (a - z).toNat

/-- **Crittenden–Vanden Eynden Theorem** (half-open interval form): if a list `S` of `k`
congruence classes covers every integer in `[a, a + 2 ^ k)`, then `S` covers all integers. -/
theorem coversAllInt_of_covers_Ico {S : List CongruenceClass} (a : ℤ)
    (h : ∀ z : ℤ, a ≤ z → z < a + (2 ^ S.length : ℤ) → ∃ i : Fin S.length, (S.get i).Covers z) :
    CoversAllInt S := by
  classical
  -- Step 1: Assume `z₀` is uncovered and replace zero moduli by positive non-divisors of `z₀ - rᵢ`.
  rw [coversAllInt_iff]
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨z₀, hz₀⟩
  let m : Fin S.length → ℕ := fun i ↦
    if (S.get i).modulus = 0 then (z₀ - (S.get i).residue).natAbs + 1 else (S.get i).modulus
  have hm_ne_zero : ∀ i : Fin S.length, m i ≠ 0 := fun i ↦ by
    dsimp only [m]
    split_ifs with hm0 <;> omega
  have hm_dvd_of_covers : ∀ (i : Fin S.length) (z : ℤ),
      (S.get i).Covers z → ((m i : ℤ) ∣ z - (S.get i).residue) := by
    intro i z hcov
    have hdvd : ((S.get i).modulus : ℤ) ∣ z - (S.get i).residue :=
      Int.modEq_iff_dvd.mp ((covers_iff (S.get i) z).mp hcov).symm
    dsimp only [m]
    split_ifs with hm0
    · rw [hm0, Nat.cast_zero, zero_dvd_iff] at hdvd
      exact hdvd ▸ dvd_zero _
    · exact hdvd
  have hm_not_dvd_z₀ : ∀ i : Fin S.length, ¬ ((m i : ℤ) ∣ z₀ - (S.get i).residue) := by
    intro i hdvd
    have hncov : ¬ (((S.get i).modulus : ℤ) ∣ z₀ - (S.get i).residue) := fun hc ↦
      hz₀ i ((covers_iff (S.get i) z₀).mpr (Int.modEq_iff_dvd.mpr hc).symm)
    dsimp only [m] at hdvd
    split_ifs at hdvd with hm0
    · have hsub_ne : z₀ - (S.get i).residue ≠ 0 := fun h0 ↦ hncov (h0 ▸ dvd_zero _)
      have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hsub_ne) (Int.ofNat_dvd_left.mp hdvd)
      omega
    · exact hncov hdvd
  -- Step 2: Form `f(z) = ∏ᵢ (1 - ζᵢ ^ (z - rᵢ))`; it vanishes on `[a, a + 2 ^ k)` yet `f z₀ ≠ 0`.
  let ζ : Fin S.length → ℂ := fun i ↦ Complex.exp (2 * Real.pi * Complex.I / (m i : ℂ))
  have hprim : ∀ i : Fin S.length, IsPrimitiveRoot (ζ i) (m i) :=
    fun i ↦ Complex.isPrimitiveRoot_exp (m i) (hm_ne_zero i)
  have hζ_ne : ∀ i : Fin S.length, ζ i ≠ 0 := fun _ ↦ Complex.exp_ne_zero _
  let f : ℤ → ℂ := fun z ↦ ∏ i : Fin S.length, (1 - (ζ i) ^ (z - (S.get i).residue))
  have hf_init : ∀ z : ℤ, a ≤ z → z < a + (2 ^ S.length : ℤ) → f z = 0 := by
    intro z hz1 hz2
    obtain ⟨i, hi⟩ := h z hz1 hz2
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [((hprim i).zpow_eq_one_iff_dvd _).mpr (hm_dvd_of_covers i z hi), sub_self]
  have hf_z₀ : f z₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
    sub_ne_zero.mpr fun heq ↦ hm_not_dvd_z₀ i (((hprim i).zpow_eq_one_iff_dvd _).mp heq.symm)
  -- Step 3: Expand `f` as a sum of `2 ^ k` exponentials `(ω J) ^ z`.
  let coeff : Finset (Fin S.length) → ℂ := fun J ↦ ∏ i ∈ J, -((ζ i) ^ (-(S.get i).residue))
  let ω : Finset (Fin S.length) → ℂ := fun J ↦ ∏ i ∈ J, ζ i
  have hω_ne : ∀ J : Finset (Fin S.length), ω J ≠ 0 :=
    fun J ↦ Finset.prod_ne_zero_iff.mpr fun i _ ↦ hζ_ne i
  have hf_expand : f = fun z ↦ ∑ J : Finset (Fin S.length), coeff J * (ω J) ^ z := by
    funext z
    have hfactor : ∀ i : Fin S.length,
        1 - (ζ i) ^ (z - (S.get i).residue) =
          1 + (-((ζ i) ^ (-(S.get i).residue))) * (ζ i) ^ z := fun i ↦ by
      rw [show z - (S.get i).residue = -(S.get i).residue + z by ring, zpow_add₀ (hζ_ne i)]
      ring
    simp_rw [f, hfactor]
    rw [Finset.prod_one_add, Finset.powerset_univ]
    exact Finset.sum_congr rfl fun J _ ↦ by rw [Finset.prod_mul_distrib, Finset.prod_zpow]
  -- Step 4: Annihilate `f` via the `2 ^ k` shift-difference operators and deduce `f z₀ = 0`.
  let L : List ℂ := (Finset.univ : Finset (Finset (Fin S.length))).toList.map ω
  have hL_len : L.length = 2 ^ S.length := by simp [L, Finset.length_toList]
  have hL_ne : ∀ α ∈ L, α ≠ 0 := by
    rintro α hα
    rcases List.mem_map.mp hα with ⟨J, _, rfl⟩
    exact hω_ne J
  have hdiff : ∀ z : ℤ, iterShiftDiff L f z = 0 := fun z ↦ by
    rw [hf_expand, iterShiftDiff_sum]
    exact Finset.sum_eq_zero fun J _ ↦ iterShiftDiff_mul_zpow_eq_zero_of_mem (coeff J)
      (hω_ne J) (List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ J))) z
  exact hf_z₀ (eq_zero_of_iterShiftDiff_eq_zero hL_ne hdiff a (hL_len.symm ▸ hf_init) z₀)

/-- **Crittenden–Vanden Eynden Theorem** (`[1, 2 ^ k]` form): if a list `S` of `k` congruence
classes covers every integer `z` with `1 ≤ z ≤ 2 ^ k`, then `S` covers all integers. -/
theorem coversAllInt_of_covers_Icc_one {S : List CongruenceClass}
    (h : ∀ z : ℤ, 1 ≤ z → z ≤ (2 ^ S.length : ℤ) → ∃ i : Fin S.length, (S.get i).Covers z) :
    CoversAllInt S :=
  coversAllInt_of_covers_Ico 1 fun z hz1 hz2 ↦ h z hz1 (by omega)

/-- A list `S` of `k` congruence classes covers all of `ℤ` if and only if it covers every
integer `z` with `1 ≤ z ≤ 2 ^ k`. -/
theorem coversAllInt_iff_covers_Icc_one (S : List CongruenceClass) :
    CoversAllInt S ↔
      ∀ z : ℤ, 1 ≤ z → z ≤ (2 ^ S.length : ℤ) → ∃ i : Fin S.length, (S.get i).Covers z :=
  ⟨fun h z _ _ ↦ (coversAllInt_iff S).mp h z, coversAllInt_of_covers_Icc_one⟩

end CongruenceClass

/-! ### Set-theoretic Crittenden–Vanden Eynden formulations -/

/-- **Crittenden–Vanden Eynden Theorem** for a `Finite`-indexed family of arithmetic
progressions: if `A : ι → Set ℤ` consists of arithmetic progressions and covers every integer `z`
satisfying `a < z ≤ a + 2 ^ Nat.card ι`, then `⋃ i, A i = Set.univ`. -/
theorem iUnion_eq_univ_of_isArithProg_of_Icc_subset {ι : Type*} [Finite ι] {A : ι → Set ℤ}
    (hA : ∀ i, IsArithProg (A i)) (a : ℤ)
    (hcov : ∀ z : ℤ, a < z → z ≤ a + (2 ^ Nat.card ι : ℤ) → ∃ i, z ∈ A i) :
    (⋃ i, A i) = Set.univ := by
  classical
  let e : ι ≃ Fin (Nat.card ι) := Finite.equivFin ι
  let c : Fin (Nat.card ι) → CongruenceClass :=
    fun j ↦ (hA (e.symm j)).exists_congruenceClass.choose
  have hc : ∀ j : Fin (Nat.card ι), A (e.symm j) = {z : ℤ | (c j).Covers z} :=
    fun j ↦ (hA (e.symm j)).exists_congruenceClass.choose_spec
  let S : List CongruenceClass := List.ofFn c
  have hS_len : S.length = Nat.card ι := List.length_ofFn
  have hS_all : CongruenceClass.CoversAllInt S := by
    refine CongruenceClass.coversAllInt_of_covers_Ico (a + 1) fun z hz1 hz2 ↦ ?_
    rw [hS_len] at hz2
    obtain ⟨i, hi⟩ := hcov z (by omega) (by omega)
    refine ⟨(e i).cast hS_len.symm, ?_⟩
    have hget : S.get ((e i).cast hS_len.symm) = c (e i) := by
      simp only [S, List.get_eq_getElem, List.getElem_ofFn, Fin.val_cast]
    have hmem : z ∈ A (e.symm (e i)) := by simpa only [Equiv.symm_apply_apply] using hi
    rw [hc (e i), Set.mem_ofPred_eq] at hmem
    rwa [hget]
  refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
  obtain ⟨j, hj⟩ := (CongruenceClass.coversAllInt_iff S).mp hS_all z
  refine Set.mem_iUnion.mpr ⟨e.symm (j.cast hS_len), ?_⟩
  rw [hc (j.cast hS_len), Set.mem_ofPred_eq]
  have hget : S.get j = c (j.cast hS_len) := by
    simp only [S, List.get_eq_getElem, List.getElem_ofFn]
    rfl
  rwa [← hget]

/-- **Crittenden–Vanden Eynden Theorem** (`Fin k`-indexed arithmetic progressions): if `k`
arithmetic progressions `A : Fin k → Set ℤ` cover `{1, …, 2 ^ k}`, then they cover all of `ℤ`. -/
theorem crittenden_vanden_eynden {k : ℕ} {A : Fin k → Set ℤ} (hA : ∀ i, IsArithProg (A i))
    (hcov : ∀ z : ℤ, 1 ≤ z → z ≤ (2 ^ k : ℤ) → ∃ i : Fin k, z ∈ A i) :
    ∀ z : ℤ, ∃ i : Fin k, z ∈ A i := by
  have huniv : (⋃ i, A i) = Set.univ :=
    iUnion_eq_univ_of_isArithProg_of_Icc_subset hA 0 fun z hz1 hz2 ↦ by
      rw [Nat.card_fin] at hz2
      exact hcov z (by omega) (by omega)
  exact fun z ↦ Set.mem_iUnion.mp (huniv ▸ Set.mem_univ z)

/-- **Crittenden–Vanden Eynden Theorem** (`Finset` of arithmetic progressions): if a finite set
`𝒜 : Finset (Set ℤ)` of at most `k` arithmetic progressions covers `{1, …, 2 ^ k}`, then `𝒜`
covers all of `ℤ`. -/
theorem crittenden_vanden_eynden_finset {𝒜 : Finset (Set ℤ)} {k : ℕ} (hk : 𝒜.card ≤ k)
    (hA : ∀ A ∈ 𝒜, IsArithProg A)
    (hcov : ∀ z : ℤ, 1 ≤ z → z ≤ (2 ^ k : ℤ) → ∃ A ∈ 𝒜, z ∈ A) :
    ∀ z : ℤ, ∃ A ∈ 𝒜, z ∈ A := by
  have hpow : (2 ^ 𝒜.card : ℤ) ≤ (2 ^ k : ℤ) := pow_le_pow_right₀ (by norm_num) hk
  have huniv : (⋃ x : {A // A ∈ 𝒜}, x.val) = Set.univ :=
    iUnion_eq_univ_of_isArithProg_of_Icc_subset (fun x ↦ hA x.val x.property) 0 fun z hz1 hz2 ↦ by
      rw [Nat.card_eq_fintype_card.trans (Fintype.card_coe 𝒜)] at hz2
      obtain ⟨A, hAmem, hzA⟩ := hcov z (by omega) (by linarith)
      exact ⟨⟨A, hAmem⟩, hzA⟩
  intro z
  obtain ⟨⟨A, hAmem⟩, hzA⟩ := Set.mem_iUnion.mp (huniv ▸ Set.mem_univ z)
  exact ⟨A, hAmem, hzA⟩

namespace CongruenceClass

/-! ### Dyadic partial cover and sharpness at `2 ^ k - 1` -/

/-- The dyadic partial cover of length `k`, consisting of the `k` congruence classes
`2 ^ s (mod 2 ^ (s + 1))` for `0 ≤ s < k`. -/
@[expose] def dyadicPartialCover (k : ℕ) : List CongruenceClass :=
  (List.range k).map fun s ↦ ⟨(2 ^ s : ℤ), 2 ^ (s + 1)⟩

/-- Definitional unfolding of `Int.CongruenceClass.dyadicPartialCover`. -/
lemma dyadicPartialCover_def (k : ℕ) :
    dyadicPartialCover k = (List.range k).map fun s ↦ ⟨(2 ^ s : ℤ), 2 ^ (s + 1)⟩ := rfl

/-- `dyadicPartialCover k` has length `k`. -/
@[simp]
theorem length_dyadicPartialCover (k : ℕ) : (dyadicPartialCover k).length = k := by
  rw [dyadicPartialCover_def, List.length_map, List.length_range]

/-- The `i`-th congruence class in `dyadicPartialCover k` is `2 ^ i (mod 2 ^ (i + 1))`. -/
theorem get_dyadicPartialCover (k : ℕ) (i : Fin (dyadicPartialCover k).length) :
    (dyadicPartialCover k).get i = ⟨(2 ^ (i : ℕ) : ℤ), 2 ^ ((i : ℕ) + 1)⟩ := by
  rw [List.get_eq_getElem]
  simp only [dyadicPartialCover_def, List.getElem_map, List.getElem_range]

/-- The `k` congruence classes in `dyadicPartialCover k` are pairwise disjoint. -/
theorem pairwise_disjoint_dyadicPartialCover (k : ℕ) :
    (dyadicPartialCover k).Pairwise Disjoint := by
  rw [dyadicPartialCover_def, List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
  intro s₁ s₂ _ _ hlt
  rw [disjoint_iff]
  rintro z ⟨h₁, h₂⟩
  rw [covers_iff, Int.modEq_comm, Int.modEq_iff_dvd] at h₁ h₂
  dsimp only at h₁ h₂
  push_cast at h₁ h₂
  rcases h₁ with ⟨t₁, ht₁⟩
  rcases h₂ with ⟨t₂, ht₂⟩
  have hexp : s₂ = (s₁ + 1) + (s₂ - (s₁ + 1)) := by omega
  have hdvd : ((2 ^ (s₁ + 1) : ℕ) : ℤ) ∣ ((2 ^ s₁ : ℕ) : ℤ) := by
    push_cast
    refine ⟨2 ^ (s₂ - (s₁ + 1)) + 2 * 2 ^ (s₂ - (s₁ + 1)) * t₂ - t₁, ?_⟩
    have hp1 : (2 : ℤ) ^ s₂ = (2 : ℤ) ^ (s₁ + 1) * (2 : ℤ) ^ (s₂ - (s₁ + 1)) := by
      rw [← pow_add, ← hexp]
    have hp2 : (2 : ℤ) ^ (s₂ + 1) = 2 * ((2 : ℤ) ^ (s₁ + 1) * (2 : ℤ) ^ (s₂ - (s₁ + 1))) := by
      rw [pow_succ', hp1]
    linear_combination ht₂ - ht₁ + hp1 + t₂ * hp2
  have hle : 2 ^ (s₁ + 1) ≤ 2 ^ s₁ := Nat.le_of_dvd (by positivity) (Int.ofNat_dvd.mp hdvd)
  exact Nat.not_le_of_gt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self s₁)) hle

/-- Every integer `z` in `{1, …, 2 ^ k - 1}` is covered by `dyadicPartialCover k`. -/
theorem covers_dyadicPartialCover_of_Icc {k : ℕ} {z : ℤ} (hz1 : 1 ≤ z)
    (hz2 : z ≤ (2 ^ k : ℤ) - 1) :
    ∃ i : Fin (dyadicPartialCover k).length, ((dyadicPartialCover k).get i).Covers z := by
  induction k generalizing z with
  | zero =>
    simp only [pow_zero] at hz2
    omega
  | succ k ih =>
    rcases Int.emod_two_eq_zero_or_one z with heven | hodd
    · have hz_eq : z = 2 * (z / 2) := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero heven)).symm
      have hz_div_pos : 1 ≤ z / 2 := by omega
      have hz_div_le : z / 2 ≤ (2 ^ k : ℤ) - 1 := by
        have hpow : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by ring
        linarith
      obtain ⟨i', hi'⟩ := ih hz_div_pos hz_div_le
      have hi'_lt : (i' : ℕ) + 1 < (dyadicPartialCover (k + 1)).length := by
        have hi'_bound : (i' : ℕ) < k := by simpa only [length_dyadicPartialCover] using i'.isLt
        rw [length_dyadicPartialCover (k + 1)]
        omega
      refine ⟨⟨(i' : ℕ) + 1, hi'_lt⟩, ?_⟩
      rw [get_dyadicPartialCover] at hi' ⊢
      rw [covers_iff, Int.modEq_comm, Int.modEq_iff_dvd] at hi' ⊢
      dsimp only at hi' ⊢
      push_cast at hi' ⊢
      rcases hi' with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hmul : z - (2 : ℤ) ^ ((i' : ℕ) + 1) = 2 * (z / 2 - (2 : ℤ) ^ (i' : ℕ)) := by
        linear_combination hz_eq - pow_succ' (2 : ℤ) (i' : ℕ)
      rw [hmul, ht]
      ring
    · refine ⟨⟨0, by rw [length_dyadicPartialCover (k + 1)]; omega⟩, ?_⟩
      rw [get_dyadicPartialCover, covers_iff]
      change z % 2 = 1 % 2
      omega

/-- None of the congruence classes in `dyadicPartialCover k` covers `0`. -/
theorem not_covers_zero_dyadicPartialCover (k : ℕ) (i : Fin (dyadicPartialCover k).length) :
    ¬ ((dyadicPartialCover k).get i).Covers 0 := by
  rw [get_dyadicPartialCover, covers_iff, Int.modEq_iff_dvd]
  dsimp only
  intro hdvd
  rw [sub_zero] at hdvd
  have hle : 2 ^ ((i : ℕ) + 1) ≤ 2 ^ (i : ℕ) :=
    Nat.le_of_dvd (by positivity) (Int.ofNat_dvd.mp hdvd)
  exact Nat.not_le_of_gt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self (i : ℕ))) hle

/-- For every `k : ℕ`, `dyadicPartialCover k` has `k` congruence classes covering
`{1, …, 2 ^ k - 1}` yet does not cover all of `ℤ` (showing that `2 ^ k` in the Crittenden–Vanden
Eynden theorem cannot be weakened to `2 ^ k - 1`). -/
theorem not_coversAllInt_dyadicPartialCover (k : ℕ) : ¬ CoversAllInt (dyadicPartialCover k) :=
  fun h ↦ let ⟨i, hi⟩ := (coversAllInt_iff _).mp h 0; not_covers_zero_dyadicPartialCover k i hi

end CongruenceClass

end Int
