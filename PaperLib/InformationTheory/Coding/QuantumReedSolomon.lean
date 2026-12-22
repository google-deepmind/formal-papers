module

public import PaperLib.Data.Nat.Popcount
public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.Wilson

/-!
# CSS Quantum Reed–Solomon Codes, Binary Hamming Distance, and GF(2^m) Linear Cost

This module develops Euclidean self-orthogonality and CSS containment for prime-field full-length
Reed–Solomon codes, little-endian fixed-width binary Hamming distance identities bridging to
`Nat.bitHammingDist`, and binary CNOT (CX) multiplication weights over characteristic-2 Galois
fields:

1. **Prime-field full-length Reed–Solomon Euclidean duality and CSS containment**:
   Using Wilson's theorem (`ZMod.prod_Ico_one_prime`), every barycentric nodal unit
   `grsNodalUnit Function.injective_id i` on `ZMod p` equals `-1`
   (`InformationTheory.grsNodalUnit_zmod_id`), identifying the Euclidean dual
   `(reedSolomonCode id K)⊥` with `reedSolomonCode id (p - K)` for all `K ≤ p`
   (`InformationTheory.euclideanDual_reedSolomonCode_zmod_id`). Consequently, `C⊥ ≤ C` whenever
   `p ≤ 2 * K ≤ 2 * p` (`InformationTheory.euclideanDual_le_reedSolomonCode_zmod_id`), and for any
   odd prime `p` the code `C = reedSolomonCode (id : ZMod p → ZMod p) ((p + 1) / 2)` yields an
   `[[p, 1, (p + 1) / 2]]_p` CSS quantum Reed–Solomon code with `C⊥ ≤ C`,
   `dim C = (p + 1) / 2`, `dim C⊥ = (p - 1) / 2`, `dim C - dim C⊥ = 1`,
   `d_H(C) = (p + 1) / 2`, and `d_H(C⊥) = (p + 3) / 2`.
2. **Binary representation and Hamming distance**:
   Little-endian bit-vector conversions `InformationTheory.bitVecOfNat` and
   `InformationTheory.natOfBitVec` with round-trip identities
   (`InformationTheory.natOfBitVec_bitVecOfNat`, `InformationTheory.bitVecOfNat_natOfBitVec`,
   `InformationTheory.bitVecOfNat_mod_pow_two`), fixed-width Hamming distance
   `InformationTheory.bitHammingDist`, its agreement with `Nat.bitHammingDist` below `2 ^ M`
   (`InformationTheory.natBitHammingDist_eq_bitHammingDist`), and the power-of-two overflow shift
   identity `InformationTheory.natBitHammingDist_add_pow_two`.
3. **Characteristic-2 Galois field multiplication CX-weight**:
   The basis-dependent CNOT weight `InformationTheory.gf2MulCXWeight` of scalar multiplication on
   `GaloisField 2 k` over `ZMod 2`, its normalization `InformationTheory.gf2MulCXWeight_one`,
   positivity and `k`-lower bound for nonzero scalars
   (`InformationTheory.gf2MulCXWeight_eq_zero_iff`,
   `InformationTheory.card_le_gf2MulCXWeight_of_ne_zero`,
   `InformationTheory.gf2MulCXWeight_pos_of_ne_zero`), and the `k ^ 2` upper bound
   `InformationTheory.gf2MulCXWeight_le_sq`.

## Main declarations

* `InformationTheory.grsCode_neg_one_eq_reedSolomonCode`,
  `InformationTheory.grsNodalUnit_zmod_id`,
  `InformationTheory.euclideanDual_reedSolomonCode_zmod_id`,
  `InformationTheory.euclideanDual_le_reedSolomonCode_zmod_id`,
  `InformationTheory.isSelfOrthogonal_euclideanDual_reedSolomonCode_zmod_id`: prime-field
  full-length Reed–Solomon nodal units, Euclidean duals, and CSS containment.
* `InformationTheory.euclideanDual_le_reedSolomonCode_half_succ`,
  `InformationTheory.finrank_reedSolomonCode_half_succ`,
  `InformationTheory.finrank_euclideanDual_reedSolomonCode_half_succ`,
  `InformationTheory.finrank_sub_finrank_euclideanDual_reedSolomonCode`,
  `InformationTheory.hammingMinDist_reedSolomonCode_half_succ`,
  `InformationTheory.hammingMinDist_euclideanDual_reedSolomonCode_half_succ`,
  `InformationTheory.qrs_zmod_five_parameters`: exact `[[p, 1, (p + 1) / 2]]_p` CSS quantum
  Reed–Solomon parameters for odd primes `p` and concrete `[[5, 1, 3]]_5` witness.
* `InformationTheory.bitVecOfNat`, `InformationTheory.bitVecOfNat_def`,
  `InformationTheory.bitVecOfNat_apply`, `InformationTheory.natOfBitVec`,
  `InformationTheory.natOfBitVec_def`, `InformationTheory.natOfBitVec_bitVecOfNat`,
  `InformationTheory.bitVecOfNat_natOfBitVec`, `InformationTheory.bitVecOfNat_mod_pow_two`,
  `InformationTheory.bitHammingDist`, `InformationTheory.bitHammingDist_def`,
  `InformationTheory.bitHammingDist_self`, `InformationTheory.bitHammingDist_comm`,
  `InformationTheory.bitHammingDist_eq_sum`, `InformationTheory.bitHammingDist_eq_of_lt`,
  `InformationTheory.natBitHammingDist_eq_bitHammingDist`,
  `InformationTheory.natBitHammingDist_add_pow_two`: binary representation and Hamming distance API
  bridged to `Nat.bitHammingDist`.
* `InformationTheory.gf2MulCXWeight`, `InformationTheory.gf2MulCXWeight_def`,
  `InformationTheory.gf2MulCXWeight_zero`, `InformationTheory.gf2MulCXWeight_one`,
  `InformationTheory.gf2MulCXWeight_eq_zero_iff`,
  `InformationTheory.card_le_gf2MulCXWeight_of_ne_zero`,
  `InformationTheory.gf2MulCXWeight_pos_of_ne_zero`, `InformationTheory.gf2MulCXWeight_le_sq`:
  characteristic-2 Galois field multiplication CX-weight API and sharp bounds.

## References

* Shin Nishio, Nicolò Lo Piparo, Michael Hanks, William John Munro, Kae Nemoto, *Resource
  Reduction in Multiplexed High-Dimensional Quantum Reed-Solomon Codes*, arXiv:2206.03712 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Polynomial TauCeti

namespace InformationTheory

/-! ### Prime-field full-length Reed–Solomon Euclidean duality and CSS containment -/

section PrimeReedSolomonCSS

/-- Negating all column multipliers leaves a Generalized Reed–Solomon code unchanged:
`grsCode α (fun _ ↦ (-1 : Fˣ)) k = reedSolomonCode α k`. -/
theorem grsCode_neg_one_eq_reedSolomonCode {F ι : Type*} [Field F] (α : ι → F) (k : ℕ) :
    grsCode α (fun _ ↦ (-1 : Fˣ)) k = reedSolomonCode α k := by
  ext x
  rw [mem_grsCode, mem_reedSolomonCode]
  constructor
  · rintro ⟨f, hf, hfx⟩
    refine ⟨-f, ?_, fun i ↦ ?_⟩
    · rw [Polynomial.mem_degreeLT, Polynomial.degree_neg]
      exact Polynomial.mem_degreeLT.mp hf
    · have h := hfx i
      simp only [Units.val_neg, Units.val_one] at h
      rw [Polynomial.eval_neg, neg_eq_neg_one_mul, h]
  · rintro ⟨f, hf, hfx⟩
    refine ⟨-f, ?_, fun i ↦ ?_⟩
    · rw [Polynomial.mem_degreeLT, Polynomial.degree_neg]
      exact Polynomial.mem_degreeLT.mp hf
    · simp only [Units.val_neg, Units.val_one, Polynomial.eval_neg]
      rw [← hfx i]
      ring

/-- For a prime `p` and any evaluation coordinate `i : ZMod p` under the full-alphabet locus `id`,
the barycentric nodal weight unit `(grsNodalUnit Function.injective_id i : ZMod p)` equals `-1`
by Wilson's theorem. -/
theorem grsNodalUnit_zmod_id {p : ℕ} [Fact (Nat.Prime p)] (i : ZMod p) :
    (grsNodalUnit (Function.injective_id : Function.Injective (id : ZMod p → ZMod p)) i :
      ZMod p) = -1 := by
  rw [coe_grsNodalUnit Function.injective_id i, Finset.prod_inv_distrib]
  have hsub :
      (∏ j ∈ Finset.univ.erase i, ((id : ZMod p → ZMod p) i - id j)) =
        ∏ x ∈ Finset.univ.erase (0 : ZMod p), x := by
    refine Finset.prod_equiv (Equiv.subLeft i) (fun j ↦ ?_) (fun _ _ ↦ rfl)
    simp [sub_eq_zero, eq_comm]
  have hwilson : (∏ x ∈ Finset.univ.erase (0 : ZMod p), x) = -1 := by
    have hbij :
        (∏ x ∈ Finset.Ico 1 p, (x : ZMod p)) = ∏ x ∈ Finset.univ.erase (0 : ZMod p), x := by
      refine Finset.prod_bij (fun x (_ : x ∈ Finset.Ico 1 p) ↦ (x : ZMod p))
        (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_) (fun z hz ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_Ico] at hx
        simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true]
        intro h0
        have hval : (x : ZMod p).val = 0 := by rw [h0, ZMod.val_zero]
        rw [ZMod.val_cast_of_lt hx.2] at hval
        omega
      · rw [Finset.mem_Ico] at hx hy
        have hval := congrArg ZMod.val hxy
        rwa [ZMod.val_cast_of_lt hx.2, ZMod.val_cast_of_lt hy.2] at hval
      · simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true] at hz
        refine ⟨z.val, Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun h0 ↦ ?_, ZMod.val_lt z⟩,
          ZMod.natCast_zmod_val z⟩
        exact hz (by rw [← ZMod.natCast_zmod_val z, h0, Nat.cast_zero])
    rw [← hbij, ZMod.prod_Ico_one_prime]
  rw [hsub, hwilson, inv_neg, inv_one]

/-- For a prime `p` and any dimension bound `K ≤ p`, the Euclidean dual of the full-alphabet
Reed–Solomon code `reedSolomonCode (id : ZMod p → ZMod p) K` is the full-alphabet Reed–Solomon
code `reedSolomonCode (id : ZMod p → ZMod p) (p - K)`. -/
theorem euclideanDual_reedSolomonCode_zmod_id {p : ℕ} [Fact (Nat.Prime p)] {K : ℕ}
    (hK : K ≤ p) :
    Submodule.euclideanDual (reedSolomonCode (id : ZMod p → ZMod p) K) =
      reedSolomonCode (id : ZMod p → ZMod p) (p - K) := by
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hK' : K ≤ Fintype.card (ZMod p) := hcard.symm ▸ hK
  rw [euclideanDual_reedSolomonCode Function.injective_id hK', hcard]
  have hunit :
      grsNodalUnit (Function.injective_id : Function.Injective (id : ZMod p → ZMod p)) =
        fun _ ↦ (-1 : (ZMod p)ˣ) := by
    ext i
    simpa using grsNodalUnit_zmod_id i
  rw [hunit]
  exact grsCode_neg_one_eq_reedSolomonCode id (p - K)

/-- **CSS containment for prime-field full-length Reed–Solomon codes**: for a prime `p` and
`K ≤ p` satisfying `p ≤ 2 * K`, the Euclidean dual `(reedSolomonCode id K)⊥` is contained in
`reedSolomonCode id K`. -/
theorem euclideanDual_le_reedSolomonCode_zmod_id {p : ℕ} [Fact (Nat.Prime p)] {K : ℕ}
    (hK1 : p ≤ 2 * K) (hK2 : K ≤ p) :
    Submodule.euclideanDual (reedSolomonCode (id : ZMod p → ZMod p) K) ≤
      reedSolomonCode (id : ZMod p → ZMod p) K := by
  rw [euclideanDual_reedSolomonCode_zmod_id hK2]
  exact reedSolomonCode_mono id (by omega)

/-- For a prime `p` and `K ≤ p` satisfying `p ≤ 2 * K`, the Euclidean dual code
`(reedSolomonCode (id : ZMod p → ZMod p) K)⊥` is Euclidean self-orthogonal. -/
theorem isSelfOrthogonal_euclideanDual_reedSolomonCode_zmod_id {p : ℕ} [Fact (Nat.Prime p)]
    {K : ℕ} (hK1 : p ≤ 2 * K) (hK2 : K ≤ p) :
    (Submodule.euclideanDual (reedSolomonCode (id : ZMod p → ZMod p) K)).IsSelfOrthogonal := by
  rw [Submodule.isSelfOrthogonal_iff_le, Submodule.euclideanDual_euclideanDual]
  exact euclideanDual_le_reedSolomonCode_zmod_id hK1 hK2

private lemma odd_prime_half_succ_arith {p : ℕ} [Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
    3 ≤ p ∧ p ≤ 2 * ((p + 1) / 2) ∧ (p + 1) / 2 ≤ p ∧ 1 ≤ (p + 1) / 2 ∧
      p - (p + 1) / 2 = (p - 1) / 2 ∧ 1 ≤ (p - 1) / 2 ∧ (p - 1) / 2 ≤ p := by
  have hp : Nat.Prime p := Fact.out
  have hp_two : 2 ≤ p := hp.two_le
  have hmod : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  omega

/-- For any odd prime `p`, `C = reedSolomonCode (id : ZMod p → ZMod p) ((p + 1) / 2)` satisfies
the CSS containment condition `C⊥ ≤ C`. -/
theorem euclideanDual_le_reedSolomonCode_half_succ {p : ℕ} [Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
    Submodule.euclideanDual (reedSolomonCode (id : ZMod p → ZMod p) ((p + 1) / 2)) ≤
      reedSolomonCode (id : ZMod p → ZMod p) ((p + 1) / 2) := by
  obtain ⟨_, hK1, hK2, _⟩ := odd_prime_half_succ_arith hp2
  exact euclideanDual_le_reedSolomonCode_zmod_id hK1 hK2

/-- For any odd prime `p`, `reedSolomonCode (id : ZMod p → ZMod p) ((p + 1) / 2)` has dimension
`(p + 1) / 2` over `ZMod p`. -/
theorem finrank_reedSolomonCode_half_succ {p : ℕ} [Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
    Module.finrank (ZMod p) (reedSolomonCode (id : ZMod p → ZMod p) ((p + 1) / 2)) =
      (p + 1) / 2 := by
  obtain ⟨_, _, hK2, _⟩ := odd_prime_half_succ_arith hp2
  exact finrank_reedSolomonCode Function.injective_id (by simpa using hK2)

/-- For any odd prime `p`, the Euclidean dual of
`reedSolomonCode (id : ZMod p → ZMod p) ((p + 1) / 2)` has dimension `(p - 1) / 2` over `ZMod p`.
-/
theorem finrank_euclideanDual_reedSolomonCode_half_succ {p : ℕ} [Fact (Nat.Prime p)]
    (hp2 : p ≠ 2) :
    Module.finrank (ZMod p)
        (Submodule.euclideanDual (reedSolomonCode (id : ZMod p → ZMod p) ((p + 1) / 2))) =
      (p - 1) / 2 := by
  obtain ⟨_, _, hK2, _, hsub, _, hdual⟩ := odd_prime_half_succ_arith hp2
  rw [euclideanDual_reedSolomonCode_zmod_id hK2, hsub]
  exact finrank_reedSolomonCode Function.injective_id (by simpa using hdual)

/-- For any odd prime `p`, `C = reedSolomonCode (id : ZMod p → ZMod p) ((p + 1) / 2)` encodes
`dim C - dim C⊥ = 1` logical qudit of dimension `p`. -/
theorem finrank_sub_finrank_euclideanDual_reedSolomonCode {p : ℕ} [Fact (Nat.Prime p)]
    (hp2 : p ≠ 2) :
    Module.finrank (ZMod p) (reedSolomonCode (id : ZMod p → ZMod p) ((p + 1) / 2)) -
      Module.finrank (ZMod p)
        (Submodule.euclideanDual (reedSolomonCode (id : ZMod p → ZMod p) ((p + 1) / 2))) =
      1 := by
  rw [finrank_reedSolomonCode_half_succ hp2,
    finrank_euclideanDual_reedSolomonCode_half_succ hp2]
  obtain ⟨hp3, _⟩ := odd_prime_half_succ_arith hp2
  omega

/-- For any odd prime `p`, `reedSolomonCode (id : ZMod p → ZMod p) ((p + 1) / 2)` has exact
minimum Hamming distance `(p + 1) / 2`. -/
theorem hammingMinDist_reedSolomonCode_half_succ {p : ℕ} [Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
    (reedSolomonCode (id : ZMod p → ZMod p) ((p + 1) / 2) :
      Set (ZMod p → ZMod p)).hammingMinDist = (p + 1) / 2 := by
  obtain ⟨hp3, _, hK2, hK1, _⟩ := odd_prime_half_succ_arith hp2
  rw [hammingMinDist_reedSolomonCode Function.injective_id hK1 (by simpa using hK2),
    ZMod.card p]
  omega

/-- For any odd prime `p`, the Euclidean dual of
`reedSolomonCode (id : ZMod p → ZMod p) ((p + 1) / 2)` has exact minimum Hamming distance
`(p + 3) / 2`. -/
theorem hammingMinDist_euclideanDual_reedSolomonCode_half_succ {p : ℕ} [Fact (Nat.Prime p)]
    (hp2 : p ≠ 2) :
    (Submodule.euclideanDual (reedSolomonCode (id : ZMod p → ZMod p) ((p + 1) / 2)) :
      Set (ZMod p → ZMod p)).hammingMinDist = (p + 3) / 2 := by
  obtain ⟨hp3, _, hK2, _, hsub, hdual1, hdual2⟩ := odd_prime_half_succ_arith hp2
  rw [euclideanDual_reedSolomonCode_zmod_id hK2, hsub,
    hammingMinDist_reedSolomonCode Function.injective_id hdual1 (by simpa using hdual2),
    ZMod.card p]
  omega

local instance instFactPrimeFiveQRS : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Concrete `[[5, 1, 3]]_5` CSS quantum Reed–Solomon witness over `ZMod 5`: `C⊥ ≤ C`,
`dim C = 3`, `dim C⊥ = 2`, `dim C - dim C⊥ = 1`, `d_H(C) = 3`, and `d_H(C⊥) = 4`. -/
theorem qrs_zmod_five_parameters :
    let C := reedSolomonCode (id : ZMod 5 → ZMod 5) 3
    Submodule.euclideanDual C ≤ C ∧
      Module.finrank (ZMod 5) C = 3 ∧
      Module.finrank (ZMod 5) (Submodule.euclideanDual C) = 2 ∧
      Module.finrank (ZMod 5) C - Module.finrank (ZMod 5) (Submodule.euclideanDual C) = 1 ∧
      (C : Set (ZMod 5 → ZMod 5)).hammingMinDist = 3 ∧
      (Submodule.euclideanDual C : Set (ZMod 5 → ZMod 5)).hammingMinDist = 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using euclideanDual_le_reedSolomonCode_half_succ (p := 5) (by decide)
  · simpa using finrank_reedSolomonCode_half_succ (p := 5) (by decide)
  · simpa using finrank_euclideanDual_reedSolomonCode_half_succ (p := 5) (by decide)
  · simpa using finrank_sub_finrank_euclideanDual_reedSolomonCode (p := 5) (by decide)
  · simpa using hammingMinDist_reedSolomonCode_half_succ (p := 5) (by decide)
  · simpa using hammingMinDist_euclideanDual_reedSolomonCode_half_succ (p := 5) (by decide)

end PrimeReedSolomonCSS

/-! ### Binary representation and Hamming distance -/

section BinaryHammingDistance

/-- Length-`k` little-endian bit vector of a natural number `n`, sending bit index `j : Fin k` to
`n.testBit j.1`. -/
def bitVecOfNat (k n : ℕ) : Fin k → Bool := fun j ↦ n.testBit j.val

/-- Defining equation for `bitVecOfNat`. -/
theorem bitVecOfNat_def (k n : ℕ) :
    bitVecOfNat k n = fun j ↦ n.testBit j.val := (rfl)

/-- Coordinate evaluation of `bitVecOfNat k n` at bit index `j : Fin k`. -/
@[simp, grind =]
theorem bitVecOfNat_apply (k n : ℕ) (j : Fin k) :
    bitVecOfNat k n j = n.testBit j.val := (rfl)

/-- Natural number represented in little-endian binary by `v : Fin k → Bool`, given by
`∑ j : Fin k, if v j then 2 ^ j.1 else 0`. -/
def natOfBitVec {k : ℕ} (v : Fin k → Bool) : ℕ :=
  ∑ j : Fin k, if v j then 2 ^ j.val else 0

/-- Defining equation for `natOfBitVec`. -/
theorem natOfBitVec_def {k : ℕ} (v : Fin k → Bool) :
    natOfBitVec v = ∑ j : Fin k, if v j then 2 ^ j.val else 0 := (rfl)

/-- Converting the length-`k` bit vector of `n` back to a natural number yields `n % 2 ^ k`. -/
theorem natOfBitVec_bitVecOfNat (k n : ℕ) :
    natOfBitVec (bitVecOfNat k n) = n % 2 ^ k := by
  induction k generalizing n with
  | zero =>
    rw [natOfBitVec_def, Fin.sum_univ_zero, pow_zero, Nat.mod_one]
  | succ k ih =>
    rw [natOfBitVec_def, Fin.sum_univ_succ]
    have hhead : (if bitVecOfNat (k + 1) n 0 then 2 ^ (0 : Fin (k + 1)).val else 0) = n % 2 := by
      simp only [bitVecOfNat_apply, Fin.val_zero, pow_zero, Nat.testBit_zero]
      obtain h0 | h1 : n % 2 = 0 ∨ n % 2 = 1 := by omega
      · simp [h0]
      · simp [h1]
    have htail :
        (∑ j : Fin k, if bitVecOfNat (k + 1) n j.succ then 2 ^ (j.succ : ℕ) else 0) =
          2 * ((n / 2) % 2 ^ k) := by
      have hcongr :
          (∑ j : Fin k, if bitVecOfNat (k + 1) n j.succ then 2 ^ (j.succ : ℕ) else 0) =
            ∑ j : Fin k, 2 * (if bitVecOfNat k (n / 2) j then 2 ^ j.val else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [bitVecOfNat_apply, Fin.val_succ, Nat.testBit_succ, pow_succ]
        by_cases hb : (n / 2).testBit j.val <;> simp [hb, mul_comm]
      rw [hcongr, ← Finset.mul_sum, ← natOfBitVec_def, ih (n / 2)]
    rw [hhead, htail]
    have hdiv :
        n = 2 ^ (k + 1) * ((n / 2) / 2 ^ k) + (n % 2 + 2 * ((n / 2) % 2 ^ k)) := by
      calc n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
        _ = 2 * (2 ^ k * ((n / 2) / 2 ^ k) + (n / 2) % 2 ^ k) + n % 2 := by
            rw [Nat.div_add_mod (n / 2) (2 ^ k)]
        _ = 2 ^ (k + 1) * ((n / 2) / 2 ^ k) + (n % 2 + 2 * ((n / 2) % 2 ^ k)) := by
            rw [pow_succ']
            ring
    have hlt : n % 2 + 2 * ((n / 2) % 2 ^ k) < 2 ^ (k + 1) := by
      have h1 : n % 2 < 2 := Nat.mod_lt n (by omega)
      have h2 : (n / 2) % 2 ^ k < 2 ^ k := Nat.mod_lt (n / 2) (by positivity)
      rw [pow_succ']
      omega
    conv_rhs => rw [hdiv]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- Converting a length-`k` bit vector `v` to a natural number and back recovers `v`. -/
@[simp]
theorem bitVecOfNat_natOfBitVec {k : ℕ} (v : Fin k → Bool) :
    bitVecOfNat k (natOfBitVec v) = v := by
  induction k with
  | zero =>
    ext j
    exact Fin.elim0 j
  | succ k ih =>
    ext j
    let S : ℕ := natOfBitVec (fun i : Fin k ↦ v i.succ)
    have hval : natOfBitVec v = (if v 0 then 1 else 0) + 2 * S := by
      rw [natOfBitVec_def, Fin.sum_univ_succ]
      have h0 : (if v 0 then 2 ^ (0 : Fin (k + 1)).val else 0) = if v 0 then 1 else 0 := by
        simp
      have h1 :
          (∑ i : Fin k, if v i.succ then 2 ^ (i.succ : Fin (k + 1)).val else 0) = 2 * S := by
        have hcongr :
            (∑ i : Fin k, if v i.succ then 2 ^ (i.succ : Fin (k + 1)).val else 0) =
              ∑ i : Fin k, 2 * (if v i.succ then 2 ^ i.val else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Fin.val_succ, pow_succ]
          by_cases hv : v i.succ <;> simp [hv, mul_comm]
        rw [hcongr, ← Finset.mul_sum]
        rfl
      rw [h0, h1]
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp only [bitVecOfNat_apply, Fin.val_zero, Nat.testBit_zero, hval]
      cases v 0 <;> simp
    · simp only [bitVecOfNat_apply, Fin.val_succ, Nat.testBit_succ]
      have hdiv : natOfBitVec v / 2 = S := by
        rw [hval]
        cases v 0 <;> simp
        omega
      rw [hdiv]
      exact congrFun (ih (fun m ↦ v m.succ)) i

/-- Reducing `n` modulo `2 ^ k` preserves its length-`k` bit vector `bitVecOfNat k n`. -/
@[simp]
theorem bitVecOfNat_mod_pow_two (k n : ℕ) :
    bitVecOfNat k (n % 2 ^ k) = bitVecOfNat k n := by
  rw [← natOfBitVec_bitVecOfNat k n, bitVecOfNat_natOfBitVec]

/-- Fixed-width binary Hamming distance `bitHammingDist k a b` between natural numbers `a` and
`b`, defined as `hammingDist (bitVecOfNat k a) (bitVecOfNat k b)`. -/
def bitHammingDist (k a b : ℕ) : ℕ :=
  hammingDist (bitVecOfNat k a) (bitVecOfNat k b)

/-- Defining equation for `bitHammingDist`. -/
theorem bitHammingDist_def (k a b : ℕ) :
    bitHammingDist k a b = hammingDist (bitVecOfNat k a) (bitVecOfNat k b) := (rfl)

/-- `bitHammingDist k a a = 0`. -/
@[simp]
theorem bitHammingDist_self (k a : ℕ) : bitHammingDist k a a = 0 :=
  hammingDist_self _

/-- Symmetry of `bitHammingDist`. -/
theorem bitHammingDist_comm (k a b : ℕ) : bitHammingDist k a b = bitHammingDist k b a :=
  hammingDist_comm _ _

/-- Sum formula for `bitHammingDist k a b` over bit positions `j : Fin k`. -/
theorem bitHammingDist_eq_sum (k a b : ℕ) :
    bitHammingDist k a b = ∑ j : Fin k, if a.testBit j.val ≠ b.testBit j.val then 1 else 0 := by
  rw [bitHammingDist_def, hammingDist, Finset.card_filter]
  rfl

/-- Increasing the bit-width from `M` to `N ≥ M` does not change `bitHammingDist` when `a < 2 ^ M`
and `b < 2 ^ M`. -/
theorem bitHammingDist_eq_of_lt {a b M N : ℕ} (ha : a < 2 ^ M) (hb : b < 2 ^ M) (hMN : M ≤ N) :
    bitHammingDist N a b = bitHammingDist M a b := by
  rw [bitHammingDist_eq_sum, bitHammingDist_eq_sum]
  have hsub :
      (∑ j : Fin N, if a.testBit j.val ≠ b.testBit j.val then 1 else 0) =
        ∑ j ∈ Finset.univ.map (Fin.castLEEmb hMN),
          if a.testBit j.val ≠ b.testBit j.val then 1 else 0 := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
    have hjM : M ≤ j.val := by
      by_contra hlt
      exact hj (Finset.mem_map.mpr ⟨⟨j.val, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, rfl⟩)
    have ha_bit : a.testBit j.val = false :=
      Nat.testBit_eq_false_of_lt (ha.trans_le (Nat.pow_le_pow_right (by omega) hjM))
    have hb_bit : b.testBit j.val = false :=
      Nat.testBit_eq_false_of_lt (hb.trans_le (Nat.pow_le_pow_right (by omega) hjM))
    simp [ha_bit, hb_bit]
  rw [hsub, Finset.sum_map]
  rfl

/-- For any bit-width bound `M` with `a < 2 ^ M` and `b < 2 ^ M`, the intrinsic binary Hamming
distance `Nat.bitHammingDist a b` equals `bitHammingDist M a b`. -/
theorem natBitHammingDist_eq_bitHammingDist {a b M : ℕ} (ha : a < 2 ^ M) (hb : b < 2 ^ M) :
    Nat.bitHammingDist a b = bitHammingDist M a b := by
  rw [Nat.bitHammingDist_def, Nat.popcount_eq_card_filter_range, bitHammingDist_eq_sum,
    Fin.sum_univ_eq_sum_range (fun j ↦ if a.testBit j ≠ b.testBit j then 1 else 0),
    ← Finset.card_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_xor, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨_, hne⟩
    refine ⟨?_, hne⟩
    by_contra hjM
    have ha_bit : a.testBit j = false :=
      Nat.testBit_eq_false_of_lt (ha.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
    have hb_bit : b.testBit j = false :=
      Nat.testBit_eq_false_of_lt (hb.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
    exact hne (ha_bit.trans hb_bit.symm)
  · rintro ⟨_, hne⟩
    refine ⟨?_, hne⟩
    by_contra hge
    have hlt2 : a ^^^ b < 2 ^ j := lt_of_le_of_lt (by omega) j.lt_two_pow_self
    have hbit : (a ^^^ b).testBit j = false := Nat.testBit_eq_false_of_lt hlt2
    rw [Nat.testBit_xor, bne_eq_false_iff_eq] at hbit
    exact hne hbit

private lemma testBit_two_pow_add_eq_true {k a : ℕ} (ha : a < 2 ^ k) :
    (2 ^ k + a).testBit k = true := by
  induction k generalizing a with
  | zero =>
    have ha0 : a = 0 := by omega
    simp [ha0]
  | succ k ih =>
    rw [Nat.testBit_succ]
    have hdiv : (2 ^ (k + 1) + a) / 2 = 2 ^ k + a / 2 := by
      rw [pow_succ']
      omega
    have hadiv : a / 2 < 2 ^ k := by
      rw [pow_succ'] at ha
      omega
    rw [hdiv]
    exact ih hadiv

/-- Adding `2 ^ k` to `a < 2 ^ k` flips bit `k` from `0` to `1` while preserving bits `< k`, so for
`b < 2 ^ k` one has `Nat.bitHammingDist (2 ^ k + a) b = bitHammingDist k a b + 1`. -/
theorem natBitHammingDist_add_pow_two {a b k : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    Nat.bitHammingDist (2 ^ k + a) b = bitHammingDist k a b + 1 := by
  have ha1 : 2 ^ k + a < 2 ^ (k + 1) := by rw [pow_succ']; omega
  have hb1 : b < 2 ^ (k + 1) := hb.trans (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k))
  rw [natBitHammingDist_eq_bitHammingDist ha1 hb1, bitHammingDist_eq_sum, Fin.sum_univ_castSucc,
    bitHammingDist_eq_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmod : (2 ^ k + a) % 2 ^ k = a := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt ha]
    have hbit : (2 ^ k + a).testBit j.val = a.testBit j.val := by
      have hj := Nat.testBit_mod_two_pow (2 ^ k + a) k j.val
      rw [hmod, decide_eq_true j.isLt, Bool.true_and] at hj
      exact hj.symm
    simp [hbit]
  · have hbit_hi : (2 ^ k + a).testBit k = true := testBit_two_pow_add_eq_true ha
    have hbit_b : b.testBit k = false := Nat.testBit_eq_false_of_lt hb
    simp [hbit_hi, hbit_b]

end BinaryHammingDistance

/-! ### Characteristic-2 Galois field multiplication CX-weight -/

section GF2MulCXWeight

/-- Binary CNOT (CX) multiplication weight of a scalar `c : GaloisField 2 k` with respect to a
`ZMod 2`-basis `b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k)`, defined as the sum over
basis vectors `b p` of the Hamming weights of the coordinate vectors `b.repr (c * b p)`. -/
noncomputable def gf2MulCXWeight {k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k)) (c : GaloisField 2 k) : ℕ :=
  ∑ p : Fin k, hammingNorm (b.repr (c * b p))

/-- Defining equation for `gf2MulCXWeight`. -/
theorem gf2MulCXWeight_def {k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k)) (c : GaloisField 2 k) :
    gf2MulCXWeight b c = ∑ p : Fin k, hammingNorm (b.repr (c * b p)) := (rfl)

/-- Multiplication by `0` has CX-weight `0`. -/
@[simp]
theorem gf2MulCXWeight_zero {k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k)) :
    gf2MulCXWeight b 0 = 0 := by
  simp [gf2MulCXWeight_def]

/-- Multiplication by `1` acts as the identity on any `ZMod 2`-basis of `GaloisField 2 k`, and
therefore has CX-weight `k`. -/
@[simp]
theorem gf2MulCXWeight_one {k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k)) :
    gf2MulCXWeight b 1 = k := by
  rw [gf2MulCXWeight_def]
  have hterm : ∀ p : Fin k, hammingNorm (b.repr (1 * b p)) = 1 := by
    intro p
    rw [one_mul, b.repr_self, hammingNorm]
    have hfilt :
        (Finset.univ.filter fun q : Fin k ↦ (Finsupp.single p (1 : ZMod 2)) q ≠ 0) = {p} := by
      ext q
      simp [Finsupp.single_apply, eq_comm]
    rw [hfilt, Finset.card_singleton]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- Every nonzero scalar `c ≠ 0` in `GaloisField 2 k` sends each basis vector `b p` to a nonzero
element, so `gf2MulCXWeight b c ≥ k` (with equality at `c = 1`). -/
theorem card_le_gf2MulCXWeight_of_ne_zero {k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k)) {c : GaloisField 2 k} (hc : c ≠ 0) :
    k ≤ gf2MulCXWeight b c := by
  rw [gf2MulCXWeight_def]
  have hterm : ∀ p : Fin k, 1 ≤ hammingNorm (b.repr (c * b p)) := fun p ↦ by
    have hbp : b p ≠ 0 := b.ne_zero p
    have hmul : c * b p ≠ 0 := mul_ne_zero hc hbp
    have hrepr : (b.repr (c * b p) : Fin k → ZMod 2) ≠ 0 := by
      intro h0
      apply hmul
      apply b.repr.injective
      ext q
      simpa using congrFun h0 q
    exact Nat.pos_of_ne_zero (mt hammingNorm_eq_zero.mp hrepr)
  calc k = ∑ _ : Fin k, 1 := by simp
    _ ≤ ∑ p : Fin k, hammingNorm (b.repr (c * b p)) := Finset.sum_le_sum fun p _ ↦ hterm p

/-- For `k ≥ 1`, `gf2MulCXWeight b c = 0` if and only if `c = 0`. -/
@[simp]
theorem gf2MulCXWeight_eq_zero_iff {k : ℕ} (hk : 1 ≤ k)
    (b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k)) {c : GaloisField 2 k} :
    gf2MulCXWeight b c = 0 ↔ c = 0 := by
  constructor
  · intro h0
    by_contra hc
    have hle := card_le_gf2MulCXWeight_of_ne_zero b hc
    omega
  · rintro rfl
    exact gf2MulCXWeight_zero b

/-- For `k ≥ 1` and any nonzero scalar `c ≠ 0` in `GaloisField 2 k`, `0 < gf2MulCXWeight b c`. -/
theorem gf2MulCXWeight_pos_of_ne_zero {k : ℕ} (hk : 1 ≤ k)
    (b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k)) {c : GaloisField 2 k} (hc : c ≠ 0) :
    0 < gf2MulCXWeight b c :=
  lt_of_lt_of_le hk (card_le_gf2MulCXWeight_of_ne_zero b hc)

/-- For every `ZMod 2`-basis `b` of `GaloisField 2 k` and scalar `c`,
`gf2MulCXWeight b c ≤ k ^ 2`. -/
theorem gf2MulCXWeight_le_sq {k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k)) (c : GaloisField 2 k) :
    gf2MulCXWeight b c ≤ k ^ 2 := by
  rw [gf2MulCXWeight_def, sq]
  calc ∑ p : Fin k, hammingNorm (b.repr (c * b p))
      ≤ ∑ _ : Fin k, k := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        simpa using hammingNorm_le_card_fintype (x := (b.repr (c * b p) : Fin k → ZMod 2))
    _ = k * k := by simp

end GF2MulCXWeight

end InformationTheory
