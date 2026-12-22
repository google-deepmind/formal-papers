/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.BinaryBCH
public import PaperLib.LinearAlgebra.Matrix.Spark
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.GeomSum

/-!
# Primitive and Shortened Binary BCH Parity-Check Matrices and Codes

This module extends `PaperLib.InformationTheory.Coding.BinaryBCH` (`TauCeti.binaryBCHCode` and
`TauCeti.binaryBCHSyndromeMap`) with explicit binary parity-check matrices over `ZMod 2`, all-ones
codeword and collapse-threshold characterizations, matrix spark lower bounds, and column-shortened
binary BCH syndrome-source sensing matrices of arbitrary block length. All results are proved
under standard Lean axioms:

1. **Primitive elements and `ZMod 2`-coordinates of `GaloisField 2 t`**: chooses a multiplicative
   generator `bchPrimitiveUnit t : (GaloisField 2 t)ˣ` (with underlying field element
   `bchPrimitiveElement t` of order `2 ^ t - 1` when `1 ≤ t`) and a `ZMod 2`-linear coordinate
   equivalence `bchCoordEquiv` between `GaloisField 2 t` and `Fin t → ZMod 2` when `t ≠ 0`.
2. **Parity-check matrix representation of `TauCeti.binaryBCHCode`**: defines
   `bchParityCheckMatrix t k : Matrix (Fin k × Fin t) (Fin (2 ^ t - 1)) (ZMod 2)` by expanding the
   odd power evaluations `(α ^ (2 * s + 1)) ^ r` in `ZMod 2`-coordinates and proves
   `LinearMap.ker (bchParityCheckMatrix t k).mulVecLin =`
   `TauCeti.binaryBCHCode (bchPrimitiveUnit t) k` and `TauCeti.LinearCode.IsParityCheckMatrix`.
3. **All-ones membership, collapse threshold, and spark bounds**: proves that `(fun _ ↦ 1)`
   belongs to `TauCeti.binaryBCHCode α k` (so the code is nontrivial) iff `k < 2 ^ (t - 1)` when
   `1 ≤ t`, proves collapse `TauCeti.binaryBCHCode α k = ⊥` when `2 ^ (t - 1) ≤ k`, and deduces
   via `TauCeti.two_mul_add_one_le_hammingNorm_of_mem_binaryBCHCode` that
   `((2 * k : ℕ) : ℕ∞) < (bchParityCheckMatrix t k).spark` and syndrome injectivity hold for all
   `t, k : ℕ`.
4. **Shortened binary BCH syndrome matrices**: defines `shortenedBCHExp`, `shortenedBCHAmbientExp`,
   `shortenedBCHRows`, and `shortenedBCHMatrix n₀ k` by selecting exponent `t = ⌊log₂(n₀ + 1)⌋`
   when `n₀ + 1 = 2 ^ t` and shortening exponent `t + 1` to the first `n₀` columns otherwise,
   proving `((2 * k : ℕ) : ℕ∞) < (shortenedBCHMatrix n₀ k).spark`, syndrome injectivity on words
   of Hamming weight at most `k`, and `(shortenedBCHRows n₀ k : ℝ) < (4 / 3) * k * log₂(n₀ + 1)`
   for `7 ≤ n₀` and `1 ≤ k`.
5. **Non-vacuity and sharpness witnesses**: verifies `ones_mem_binaryBCHCode` and spark `> 2` at
   `t = 3, k = 1`, proves sharpness of `k < 2 ^ (t - 1)` at `t = 3, k = 4` (where `(fun _ ↦ 1)`
   fails membership and `TauCeti.binaryBCHCode (bchPrimitiveUnit 3) 4 = ⊥`), and exhibits a
   concrete shortened instance at `n₀ = 10, k = 2` together with sharpness of `1 ≤ k`.

## Main definitions

* `InformationTheory.bchPrimitiveUnit`, `InformationTheory.bchPrimitiveElement`,
  `InformationTheory.bchCoordEquiv`: chosen primitive element and `ZMod 2`-coordinate isomorphism
  for `GaloisField 2 t`.
* `InformationTheory.bchParityCheckMatrix`: explicit `(k * t) × (2 ^ t - 1)` narrow-sense
  primitive binary BCH parity-check matrix over `ZMod 2`.
* `InformationTheory.shortenedBCHExp`, `InformationTheory.shortenedBCHAmbientExp`,
  `InformationTheory.shortenedBCHRows`, `InformationTheory.shortenedBCHMatrix`: column-shortened
  binary BCH syndrome matrix of block length `n₀` and designed sparsity `k`.

## Main results

* `InformationTheory.orderOf_bchPrimitiveUnit`, `InformationTheory.orderOf_bchPrimitiveElement`,
  `InformationTheory.isPrimitiveRoot_bchPrimitiveElement`,
  `InformationTheory.bchPrimitiveElement_pow_eq_one_iff`: primitive order and root-of-unity API.
* `InformationTheory.mulVec_bchParityCheckMatrix_eq_zero_iff`,
  `InformationTheory.ker_mulVecLin_bchParityCheckMatrix`,
  `InformationTheory.isParityCheckMatrix_bchParityCheckMatrix`: equivalence between the nullspace
  of `bchParityCheckMatrix t k` and `TauCeti.binaryBCHCode (bchPrimitiveUnit t) k`.
* `InformationTheory.ones_mem_binaryBCHCode`, `InformationTheory.binaryBCHCode_ne_bot`,
  `InformationTheory.ones_notMem_binaryBCHCode`, `InformationTheory.binaryBCHCode_eq_bot_of_le`:
  all-ones codeword membership and collapse threshold at `k = 2 ^ (t - 1)`.
* `InformationTheory.lt_spark_bchParityCheckMatrix`,
  `InformationTheory.bchParityCheckMatrix_injective_on_hammingNorm_le`,
  `InformationTheory.lt_spark_shortenedBCHMatrix`,
  `InformationTheory.shortenedBCHMatrix_injective_on_hammingNorm_le`: matrix spark lower bounds
  `> 2 * k` and syndrome injectivity on words of weight `≤ k`.
* `InformationTheory.shortenedBCHRows_lt_four_thirds_mul_logb`: logarithmic row bound
  `(shortenedBCHRows n₀ k : ℝ) < (4 / 3) * k * log₂(n₀ + 1)` for `7 ≤ n₀` and `1 ≤ k`.

## References

* R. C. Bose and D. K. Ray-Chaudhuri, *On a class of error correcting binary group codes*,
  Information and Control **3** (1960), 68–79, `doi:10.1016/s0019-9958(60)90287-4`.
* A. Hocquenghem, *Codes correcteurs d'erreurs*, Chiffres **2** (1959), 147–156, `Zbl 0090.34608`.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977, `doi:10.1016/s0924-6509(08)x7030-8`, `ISBN 0444851933`.
* S. Lin and D. J. Costello, Jr., *Error Control Coding*, Pearson Prentice Hall, 2004,
  `ISBN 9780130426727`.
* Yahia Shabara, C. Emre Koksal, Eylem Ekici, *How Long to Estimate Sparse MIMO Channels*,
  arXiv:2101.07287 (2021) (source licensed under CC BY 4.0).

## Tags

coding theory, BCH code, parity-check matrix, matrix spark, finite field
-/

public section

open scoped Matrix
open TauCeti

namespace InformationTheory

/-! ### Section 1: Primitive Elements and Binary Coordinates of `GaloisField 2 t` -/

/-- A chosen multiplicative generator of `(GaloisField 2 t)ˣ`. -/
noncomputable def bchPrimitiveUnit (t : ℕ) : (GaloisField 2 t)ˣ :=
  (IsCyclic.exists_generator (α := (GaloisField 2 t)ˣ)).choose

/-- Definitional equation for `bchPrimitiveUnit`. -/
theorem bchPrimitiveUnit_def (t : ℕ) :
    bchPrimitiveUnit t = (IsCyclic.exists_generator (α := (GaloisField 2 t)ˣ)).choose := by
  rfl

/-- For `1 ≤ t`, `bchPrimitiveUnit t` has multiplicative order `2 ^ t - 1`. -/
theorem orderOf_bchPrimitiveUnit {t : ℕ} (ht : 1 ≤ t) :
    orderOf (bchPrimitiveUnit t) = 2 ^ t - 1 := by
  have hg := (IsCyclic.exists_generator (α := (GaloisField 2 t)ˣ)).choose_spec
  rw [bchPrimitiveUnit_def, orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units,
    GaloisField.card 2 t (by omega)]

/-- The underlying element in `GaloisField 2 t` of `bchPrimitiveUnit t`. -/
noncomputable def bchPrimitiveElement (t : ℕ) : GaloisField 2 t :=
  (bchPrimitiveUnit t : GaloisField 2 t)

/-- Definitional equation for `bchPrimitiveElement`. -/
theorem bchPrimitiveElement_def (t : ℕ) :
    bchPrimitiveElement t = (bchPrimitiveUnit t : GaloisField 2 t) := by
  rfl

/-- `bchPrimitiveElement t` is always nonzero. -/
theorem bchPrimitiveElement_ne_zero (t : ℕ) : bchPrimitiveElement t ≠ 0 :=
  Units.ne_zero _

/-- For `1 ≤ t`, `bchPrimitiveElement t` has multiplicative order `2 ^ t - 1`. -/
theorem orderOf_bchPrimitiveElement {t : ℕ} (ht : 1 ≤ t) :
    orderOf (bchPrimitiveElement t) = 2 ^ t - 1 := by
  rw [bchPrimitiveElement_def, orderOf_units, orderOf_bchPrimitiveUnit ht]

/-- For `1 ≤ t`, `bchPrimitiveElement t` is a primitive `(2 ^ t - 1)`-th root of unity. -/
theorem isPrimitiveRoot_bchPrimitiveElement {t : ℕ} (ht : 1 ≤ t) :
    IsPrimitiveRoot (bchPrimitiveElement t) (2 ^ t - 1) :=
  IsPrimitiveRoot.iff_orderOf.mpr (orderOf_bchPrimitiveElement ht)

/-- For `1 ≤ t`, `(bchPrimitiveElement t) ^ (2 ^ t - 1) = 1`. -/
theorem bchPrimitiveElement_pow_card_sub_one {t : ℕ} (ht : 1 ≤ t) :
    bchPrimitiveElement t ^ (2 ^ t - 1) = 1 := by
  rw [← orderOf_bchPrimitiveElement ht, pow_orderOf_eq_one]

/-- For `1 ≤ t`, `(bchPrimitiveElement t) ^ m = 1` iff `(2 ^ t - 1) ∣ m`. -/
theorem bchPrimitiveElement_pow_eq_one_iff {t : ℕ} (ht : 1 ≤ t) (m : ℕ) :
    bchPrimitiveElement t ^ m = 1 ↔ (2 ^ t - 1) ∣ m := by
  rw [← orderOf_bchPrimitiveElement ht, orderOf_dvd_iff_pow_eq_one]

/-- A `ZMod 2`-linear coordinate equivalence `GaloisField 2 t ≃ₗ[ZMod 2] (Fin t → ZMod 2)` when
`t ≠ 0`. -/
noncomputable def bchCoordEquiv {t : ℕ} (ht : t ≠ 0) :
    GaloisField 2 t ≃ₗ[ZMod 2] (Fin t → ZMod 2) :=
  LinearEquiv.ofFinrankEq (GaloisField 2 t) (Fin t → ZMod 2)
    (by rw [GaloisField.finrank 2 ht, Module.finrank_pi, Fintype.card_fin])

/-- Definitional equation for `bchCoordEquiv`. -/
theorem bchCoordEquiv_def {t : ℕ} (ht : t ≠ 0) :
    bchCoordEquiv ht = LinearEquiv.ofFinrankEq (GaloisField 2 t) (Fin t → ZMod 2)
      (by rw [GaloisField.finrank 2 ht, Module.finrank_pi, Fintype.card_fin]) := by
  rfl

/-! ### Section 2: BCH Parity-Check Matrix Representation of `TauCeti.binaryBCHCode` -/

/-- The `(k * t) × (2 ^ t - 1)` narrow-sense primitive binary BCH parity-check matrix over
`ZMod 2`, indexed by rows `Fin k × Fin t` and columns `Fin (2 ^ t - 1)`. -/
noncomputable def bchParityCheckMatrix (t k : ℕ) :
    Matrix (Fin k × Fin t) (Fin (2 ^ t - 1)) (ZMod 2) :=
  Matrix.of fun p r ↦ bchCoordEquiv p.2.pos.ne' ((bchPrimitiveElement t ^ (2 * p.1.val +
      1)) ^ r.val)
    p.2

/-- Definitional equation for `bchParityCheckMatrix`. -/
theorem bchParityCheckMatrix_def (t k : ℕ) :
    bchParityCheckMatrix t k = Matrix.of fun p r ↦
      bchCoordEquiv p.2.pos.ne' ((bchPrimitiveElement t ^ (2 * p.1.val + 1)) ^ r.val) p.2 := by
  rfl

/-- Entry formula for `bchParityCheckMatrix`. -/
@[simp, grind =]
theorem bchParityCheckMatrix_apply (t k : ℕ) (p : Fin k × Fin t) (r : Fin (2 ^ t - 1)) :
    bchParityCheckMatrix t k p r =
      bchCoordEquiv p.2.pos.ne' ((bchPrimitiveElement t ^ (2 * p.1.val + 1)) ^ r.val) p.2 := by
  rfl

private lemma zmodCastHom_mul_eq_smul (t : ℕ) (a : ZMod 2) (z : GaloisField 2 t) :
    ZMod.castHom (by norm_num) (GaloisField 2 t) a * z = a • z := by
  rcases ZMod.natCast_zmod_surjective a with ⟨m, rfl⟩
  rw [map_natCast, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

/-- A binary word `x` lies in the right kernel of `bchParityCheckMatrix t k` if and only if its
`TauCeti.binaryBCHSyndromeMap t k (bchPrimitiveUnit t)` syndrome vanishes. -/
theorem mulVec_bchParityCheckMatrix_eq_zero_iff {t k : ℕ} {x : Fin (2 ^ t - 1) → ZMod 2} :
    bchParityCheckMatrix t k *ᵥ x = 0 ↔
      TauCeti.binaryBCHSyndromeMap t k (bchPrimitiveUnit t) x = 0 := by
  rcases eq_or_ne t 0 with rfl | ht
  · refine ⟨fun _ ↦ funext fun _ ↦ ?_, fun _ ↦ funext fun p ↦ p.2.elim0⟩
    rw [TauCeti.binaryBCHSyndromeMap_apply]
    simp
  · have hrow (s : Fin k) (j : Fin t) :
        (bchParityCheckMatrix t k *ᵥ x) (s, j) =
          bchCoordEquiv ht (TauCeti.binaryBCHSyndromeMap t k (bchPrimitiveUnit t) x s) j := by
      rw [Matrix.mulVec, dotProduct, TauCeti.binaryBCHSyndromeMap_apply, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [bchParityCheckMatrix_apply, zmodCastHom_mul_eq_smul, map_smul, Pi.smul_apply,
        smul_eq_mul, mul_comm, bchPrimitiveElement_def, ← pow_mul]
    refine ⟨fun h ↦ funext fun s ↦ ?_, fun h ↦ funext fun ⟨s, j⟩ ↦ ?_⟩
    · have heq : bchCoordEquiv ht
          (TauCeti.binaryBCHSyndromeMap t k (bchPrimitiveUnit t) x s) = 0 :=
        funext fun j ↦ (hrow s j).symm.trans (congr_fun h (s, j))
      exact (bchCoordEquiv ht).map_eq_zero_iff.mp heq
    · rw [hrow s j, congr_fun h s, Pi.zero_apply, map_zero, Pi.zero_apply, Pi.zero_apply]

/-- The right nullspace of `bchParityCheckMatrix t k` coincides with the canonical binary BCH
code `TauCeti.binaryBCHCode (bchPrimitiveUnit t) k`. -/
theorem ker_mulVecLin_bchParityCheckMatrix (t k : ℕ) :
    LinearMap.ker (bchParityCheckMatrix t k).mulVecLin =
      TauCeti.binaryBCHCode (bchPrimitiveUnit t) k := by
  ext x
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mulVec_bchParityCheckMatrix_eq_zero_iff,
    TauCeti.binaryBCHCode_def, LinearMap.mem_ker]

/-- `bchParityCheckMatrix t k` is a parity-check matrix for
`TauCeti.binaryBCHCode (bchPrimitiveUnit t) k`. -/
theorem isParityCheckMatrix_bchParityCheckMatrix (t k : ℕ) :
    (TauCeti.binaryBCHCode (bchPrimitiveUnit t) k).IsParityCheckMatrix
      (bchParityCheckMatrix t k) := by
  rw [LinearCode.isParityCheckMatrix_def, Matrix.checkedBy_def,
    ker_mulVecLin_bchParityCheckMatrix]

/-! ### Section 3: All-Ones Membership, Collapse Threshold, and Spark Bounds -/

private lemma zmod_two_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl ha
  · rfl

private lemma two_pow_eq_two_mul_pred {t : ℕ} (ht : 1 ≤ t) :
    2 ^ t = 2 * 2 ^ (t - 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0) with ⟨m, rfl⟩
  simp [pow_succ, mul_comm]

/-- Whenever `k < 2 ^ (t - 1)`, the all-ones word belongs to `TauCeti.binaryBCHCode α k` for any
primitive unit `α : (GaloisField 2 t)ˣ`. -/
theorem ones_mem_binaryBCHCode {t k : ℕ} {α : (GaloisField 2 t)ˣ}
    (hα : orderOf α = 2 ^ t - 1) (hk : k < 2 ^ (t - 1)) :
    (fun _ ↦ (1 : ZMod 2)) ∈ TauCeti.binaryBCHCode α k := by
  rw [TauCeti.mem_binaryBCHCode_iff]
  intro s
  have hs_lt : s.val < k := s.isLt
  have ht2 : 2 ≤ t := by
    by_contra hlt
    have hpow : 2 ^ (t - 1) = 1 := by
      have : t - 1 = 0 := by omega
      rw [this, pow_zero]
    omega
  have hodd_lt : 2 * s.val + 1 < 2 ^ t - 1 := by
    have := two_pow_eq_two_mul_pred (by omega : 1 ≤ t)
    omega
  set β : GaloisField 2 t := (α : GaloisField 2 t) ^ (2 * s.val + 1)
  have hβ_ne_one : β ≠ 1 := by
    intro h1
    have hu : α ^ (2 * s.val + 1) = 1 := Units.ext h1
    have hdvd := orderOf_dvd_iff_pow_eq_one.mpr hu
    rw [hα] at hdvd
    exact Nat.not_dvd_of_pos_of_lt (by omega) hodd_lt hdvd
  have hβ_pow : β ^ (2 ^ t - 1) = 1 := by
    dsimp only [β]
    rw [← pow_mul, mul_comm (2 * s.val + 1), pow_mul, ← Units.val_pow_eq_pow_val, ← hα,
      pow_orderOf_eq_one, Units.val_one, one_pow]
  have hsum : ∑ i : Fin (2 ^ t - 1), β ^ i.val = ∑ r ∈ Finset.range (2 ^ t - 1), β ^ r :=
    Fin.sum_univ_eq_sum_range (fun r ↦ β ^ r) (2 ^ t - 1)
  simp only [map_one, one_mul]
  calc ∑ i : Fin (2 ^ t - 1), (α : GaloisField 2 t) ^ ((2 * s.val + 1) * i.val)
      = ∑ i : Fin (2 ^ t - 1), β ^ i.val := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [β]; rw [pow_mul]
    _ = 0 := by rw [hsum, geom_sum_eq hβ_ne_one, hβ_pow, sub_self, zero_div]

/-- For `1 ≤ t`, `k < 2 ^ (t - 1)`, and primitive `α`, `TauCeti.binaryBCHCode α k` is nontrivial
(`≠ ⊥`). -/
theorem binaryBCHCode_ne_bot {t k : ℕ} (ht : 1 ≤ t) {α : (GaloisField 2 t)ˣ}
    (hα : orderOf α = 2 ^ t - 1) (hk : k < 2 ^ (t - 1)) :
    TauCeti.binaryBCHCode α k ≠ ⊥ := by
  intro hbot
  have hmem := ones_mem_binaryBCHCode hα hk
  rw [hbot, Submodule.mem_bot] at hmem
  have hpos : 0 < 2 ^ t - 1 := by
    have : 2 ≤ 2 ^ t := le_trans (by decide : 2 ≤ 2 ^ 1)
      (Nat.pow_le_pow_right (by decide) ht)
    omega
  exact one_ne_zero (congr_fun hmem ⟨0, hpos⟩)

/-- Whenever `1 ≤ t` and `2 ^ (t - 1) ≤ k`, the all-ones word does not belong to
`TauCeti.binaryBCHCode α k` (for `orderOf α = 2 ^ t - 1`). -/
theorem ones_notMem_binaryBCHCode {t k : ℕ} (ht : 1 ≤ t) {α : (GaloisField 2 t)ˣ}
    (hα : orderOf α = 2 ^ t - 1) (hk : 2 ^ (t - 1) ≤ k) :
    (fun _ ↦ (1 : ZMod 2)) ∉ TauCeti.binaryBCHCode α k := by
  intro hmem
  have := two_pow_eq_two_mul_pred ht
  have hpow_pos : 1 ≤ 2 ^ (t - 1) := Nat.one_le_pow _ 2 (by decide)
  let s : Fin k := ⟨2 ^ (t - 1) - 1, by omega⟩
  have hs := (TauCeti.mem_binaryBCHCode_iff.mp hmem) s
  have h2s1 : 2 * s.val + 1 = 2 ^ t - 1 := by dsimp [s]; omega
  have hpow_one : (α : GaloisField 2 t) ^ (2 ^ t - 1) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hα, pow_orderOf_eq_one, Units.val_one]
  simp only [map_one, h2s1, pow_mul, hpow_one, one_pow, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
  have hodd : ((2 ^ t - 1 : ℕ) : GaloisField 2 t) = 1 := by
    have h2 : (2 : GaloisField 2 t) = 0 := by
      simpa using CharP.cast_eq_zero (GaloisField 2 t) 2
    have hdecomp : 2 ^ t - 1 = 2 * (2 ^ (t - 1) - 1) + 1 := by omega
    rw [hdecomp]
    push_cast
    rw [h2, zero_mul, zero_add]
  rw [hodd] at hs
  exact one_ne_zero hs

/-- **Threshold collapse**: when `2 ^ (t - 1) ≤ k` (for `orderOf α = 2 ^ t - 1`),
`TauCeti.binaryBCHCode α k` collapses to the zero code `⊥`. -/
theorem binaryBCHCode_eq_bot_of_le {t k : ℕ} {α : (GaloisField 2 t)ˣ}
    (hα : orderOf α = 2 ^ t - 1) (hk : 2 ^ (t - 1) ≤ k) :
    TauCeti.binaryBCHCode α k = ⊥ := by
  rcases eq_or_ne t 0 with rfl | ht0
  · exact (Submodule.eq_bot_iff _).mpr fun x _ ↦ funext fun r ↦ Fin.elim0 r
  · have ht : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
    refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ by_contra fun hx0 ↦ ?_
    have := two_pow_eq_two_mul_pred ht
    have hpow_pos : 1 ≤ 2 ^ (t - 1) := Nat.one_le_pow _ 2 (by decide)
    have h_all_one : ∀ i : Fin (2 ^ t - 1), x i = 1 := by
      rcases eq_or_lt_of_le ht with rfl | ht2
      · intro i
        have hne0 : x i ≠ 0 := fun h0 ↦
          hx0 (funext fun j ↦ by
            have hj : j = i := Fin.ext (by have := j.isLt; have := i.isLt; omega)
            exact hj ▸ h0)
        exact zmod_two_eq_one_of_ne_zero hne0
      · set k₀ : ℕ := 2 ^ (t - 1) - 1
        have hx₀ : x ∈ TauCeti.binaryBCHCode α k₀ :=
          TauCeti.binaryBCHCode_antitone α (by omega : k₀ ≤ k) hx
        have hnt : 2 * k₀ + 1 ≤ 2 ^ t - 1 := by omega
        have hwt := TauCeti.two_mul_add_one_le_hammingNorm_of_mem_binaryBCHCode ht0 hα hnt hx₀ hx0
        have huniv : Finset.univ.filter (fun r : Fin (2 ^ t - 1) ↦ x r ≠ 0) = Finset.univ := by
          refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
          change Finset.card Finset.univ ≤ hammingNorm x
          rw [Finset.card_univ, Fintype.card_fin]
          omega
        intro i
        have hi : i ∈ Finset.univ.filter (fun r : Fin (2 ^ t - 1) ↦ x r ≠ 0) := by
          rw [huniv]; exact Finset.mem_univ i
        exact zmod_two_eq_one_of_ne_zero (Finset.mem_filter.mp hi).2
    have hx1 : (fun _ : Fin (2 ^ t - 1) ↦ (1 : ZMod 2)) = x := funext fun i ↦ (h_all_one i).symm
    exact ones_notMem_binaryBCHCode ht hα hk (hx1 ▸ hx)

private lemma ncard_support_eq_hammingNorm {α R : Type*} [Fintype α] [Zero R] [DecidableEq R]
    (x : α → R) : (Function.support x).ncard = hammingNorm x := by
  rw [hammingNorm, ← Set.ncard_coe_finset]
  congr 1; ext i; simp

/-- **BCH spark bound**: the spark of `bchParityCheckMatrix t k` strictly exceeds `2 * k` for all
`t, k : ℕ`. -/
theorem lt_spark_bchParityCheckMatrix (t k : ℕ) :
    ((2 * k : ℕ) : ℕ∞) < (bchParityCheckMatrix t k).spark := by
  have hle : ((2 * k + 1 : ℕ) : ℕ∞) ≤ (bchParityCheckMatrix t k).spark := by
    refine Matrix.le_spark_iff.mpr fun x hx hAx ↦ ?_
    rw [ncard_support_eq_hammingNorm]
    have hx_mem : x ∈ TauCeti.binaryBCHCode (bchPrimitiveUnit t) k := by
      rw [← ker_mulVecLin_bchParityCheckMatrix, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact hAx
    rcases eq_or_ne t 0 with rfl | ht0
    · exact absurd (funext fun r ↦ Fin.elim0 r) hx
    · have ht : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
      have hkt : k < 2 ^ (t - 1) := by
        by_contra hge
        rw [binaryBCHCode_eq_bot_of_le (orderOf_bchPrimitiveUnit ht) (not_lt.mp hge),
          Submodule.mem_bot] at hx_mem
        exact hx hx_mem
      have hnt : 2 * k + 1 ≤ 2 ^ t - 1 := by
        have := two_pow_eq_two_mul_pred ht
        omega
      exact_mod_cast TauCeti.two_mul_add_one_le_hammingNorm_of_mem_binaryBCHCode
        ht0 (orderOf_bchPrimitiveUnit ht) hnt hx_mem hx
  exact (show ((2 * k : ℕ) : ℕ∞) < ((2 * k + 1 : ℕ) : ℕ∞) by norm_cast; omega).trans_le hle

private lemma eq_of_two_mul_lt_spark_of_mulVec_eq {m n R : Type*} [Ring R] [DecidableEq R]
    [Fintype n] {A : Matrix m n R} {k : ℕ} (hspark : ((2 * k : ℕ) : ℕ∞) < A.spark)
    {x₁ x₂ : n → R} (hx₁ : hammingNorm x₁ ≤ k) (hx₂ : hammingNorm x₂ ≤ k)
    (hEq : A *ᵥ x₁ = A *ᵥ x₂) : x₁ = x₂ := by
  by_contra hne
  have hsub_ne : -x₁ + x₂ ≠ 0 := fun h ↦ hne (neg_add_eq_zero.mp h)
  have hAz : A *ᵥ (-x₁ + x₂) = 0 := by
    rw [Matrix.mulVec_add, Matrix.mulVec_neg, hEq, neg_add_cancel]
  have hwt : hammingNorm (-x₁ + x₂) ≤ 2 * k := by
    have htri : hammingDist x₁ x₂ ≤ hammingDist x₁ 0 + hammingDist 0 x₂ :=
      hammingDist_triangle x₁ 0 x₂
    rw [hammingDist_zero_right, hammingDist_comm 0 x₂, hammingDist_zero_right,
      hammingDist_eq_hammingNorm] at htri
    omega
  have hle := Matrix.spark_le_of_mulVec_eq_zero hsub_ne hAz
  rw [ncard_support_eq_hammingNorm] at hle
  have hlt : ((2 * k : ℕ) : ℕ∞) < ((hammingNorm (-x₁ + x₂) : ℕ) : ℕ∞) := hspark.trans_le hle
  exact (by omega : ¬ 2 * k < hammingNorm (-x₁ + x₂)) (by exact_mod_cast hlt)

/-- Syndrome injectivity for `bchParityCheckMatrix t k` on words of Hamming weight at most `k`. -/
theorem bchParityCheckMatrix_injective_on_hammingNorm_le {t k : ℕ}
    {x₁ x₂ : Fin (2 ^ t - 1) → ZMod 2} (hx₁ : hammingNorm x₁ ≤ k) (hx₂ : hammingNorm x₂ ≤ k)
    (hEq : bchParityCheckMatrix t k *ᵥ x₁ = bchParityCheckMatrix t k *ᵥ x₂) : x₁ = x₂ :=
  eq_of_two_mul_lt_spark_of_mulVec_eq (lt_spark_bchParityCheckMatrix t k) hx₁ hx₂ hEq

/-! ### Section 4: Shortened Binary BCH Syndrome Matrices for Arbitrary Block Length -/

/-- Base-`2` logarithmic exponent `⌊log₂(n₀ + 1)⌋` used in shortened binary BCH constructions. -/
def shortenedBCHExp (n₀ : ℕ) : ℕ :=
  Nat.log 2 (n₀ + 1)

/-- Definitional equation for `shortenedBCHExp`. -/
theorem shortenedBCHExp_def (n₀ : ℕ) : shortenedBCHExp n₀ = Nat.log 2 (n₀ + 1) := by
  rfl

/-- For `7 ≤ n₀`, the logarithmic BCH exponent satisfies `3 ≤ shortenedBCHExp n₀`. -/
theorem three_le_shortenedBCHExp {n₀ : ℕ} (hn₀ : 7 ≤ n₀) : 3 ≤ shortenedBCHExp n₀ :=
  Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 3 ≤ n₀ + 1)

/-- Lower dyadic bracket `2 ^ shortenedBCHExp n₀ - 1 ≤ n₀`. -/
theorem two_pow_shortenedBCHExp_sub_one_le (n₀ : ℕ) : 2 ^ shortenedBCHExp n₀ - 1 ≤ n₀ := by
  have h := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n₀)
  rw [← shortenedBCHExp_def] at h
  omega

/-- Upper dyadic bracket `n₀ < 2 ^ (shortenedBCHExp n₀ + 1) - 1`. -/
theorem lt_two_pow_shortenedBCHExp_add_one_sub_one (n₀ : ℕ) :
    n₀ < 2 ^ (shortenedBCHExp n₀ + 1) - 1 := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n₀ + 1)
  rw [← shortenedBCHExp_def] at h
  omega

/-- Ambient Galois-field exponent for a shortened binary BCH matrix of block length `n₀`: equal to
`shortenedBCHExp n₀` when `n₀ + 1` is an exact power of `2`, and `shortenedBCHExp n₀ + 1`
otherwise. -/
def shortenedBCHAmbientExp (n₀ : ℕ) : ℕ :=
  if n₀ + 1 = 2 ^ Nat.log 2 (n₀ + 1) then Nat.log 2 (n₀ + 1) else Nat.log 2 (n₀ + 1) + 1

/-- Definitional equation for `shortenedBCHAmbientExp`. -/
theorem shortenedBCHAmbientExp_def (n₀ : ℕ) :
    shortenedBCHAmbientExp n₀ =
      if n₀ + 1 = 2 ^ Nat.log 2 (n₀ + 1) then Nat.log 2 (n₀ + 1) else Nat.log 2 (n₀ + 1) + 1 := by
  rfl

/-- Every block length `n₀` embeds into the primitive BCH block length
`2 ^ shortenedBCHAmbientExp n₀ - 1`. -/
theorem le_two_pow_shortenedBCHAmbientExp_sub_one (n₀ : ℕ) :
    n₀ ≤ 2 ^ shortenedBCHAmbientExp n₀ - 1 := by
  rw [shortenedBCHAmbientExp_def]
  split_ifs with h
  · omega
  · have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n₀ + 1)
    omega

/-- Whenever `1 ≤ n₀` and `2 * k ≤ n₀`, the designed parameter `k` lies strictly below
`2 ^ (shortenedBCHAmbientExp n₀ - 1)`. -/
theorem lt_two_pow_shortenedBCHAmbientExp_sub_one {n₀ k : ℕ} (hn₀ : 1 ≤ n₀) (h2k : 2 * k ≤ n₀) :
    k < 2 ^ (shortenedBCHAmbientExp n₀ - 1) := by
  rw [shortenedBCHAmbientExp_def]
  set t := Nat.log 2 (n₀ + 1)
  split_ifs with h
  · have ht1 : 1 ≤ t := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 1 ≤ n₀ + 1)
    have := two_pow_eq_two_mul_pred ht1
    omega
  · simp only [Nat.add_sub_cancel]
    have hlt : n₀ + 1 < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n₀ + 1)
    rw [pow_succ, mul_comm] at hlt
    omega

/-- Number of parity-check rows of the shortened binary BCH matrix of block length `n₀` and
designed sparsity parameter `k`. -/
def shortenedBCHRows (n₀ k : ℕ) : ℕ :=
  k * (if n₀ + 1 = 2 ^ Nat.log 2 (n₀ + 1) then Nat.log 2 (n₀ + 1) else Nat.log 2 (n₀ + 1) + 1)

/-- Definitional equation for `shortenedBCHRows`. -/
theorem shortenedBCHRows_def (n₀ k : ℕ) :
    shortenedBCHRows n₀ k =
      k * (if n₀ + 1 = 2 ^ Nat.log 2 (n₀ + 1) then Nat.log 2 (n₀ + 1)
        else Nat.log 2 (n₀ + 1) + 1) := by
  rfl

/-- Expresses `shortenedBCHRows n₀ k` as `k * shortenedBCHAmbientExp n₀`. -/
theorem shortenedBCHRows_eq_mul_ambientExp (n₀ k : ℕ) :
    shortenedBCHRows n₀ k = k * shortenedBCHAmbientExp n₀ := by
  rfl

/-- When `n₀ + 1 = 2 ^ shortenedBCHExp n₀`, the shortened BCH matrix uses `k * shortenedBCHExp n₀`
rows. -/
theorem shortenedBCHRows_of_add_one_eq_two_pow {n₀ k : ℕ}
    (h : n₀ + 1 = 2 ^ shortenedBCHExp n₀) : shortenedBCHRows n₀ k = k * shortenedBCHExp n₀ := by
  rw [shortenedBCHRows_def, ← shortenedBCHExp_def]
  split_ifs
  rfl

/-- When `n₀ + 1 ≠ 2 ^ shortenedBCHExp n₀`, the shortened BCH matrix uses
`k * (shortenedBCHExp n₀ + 1)` rows. -/
theorem shortenedBCHRows_of_add_one_ne_two_pow {n₀ k : ℕ}
    (h : n₀ + 1 ≠ 2 ^ shortenedBCHExp n₀) :
    shortenedBCHRows n₀ k = k * (shortenedBCHExp n₀ + 1) := by
  rw [shortenedBCHRows_def, ← shortenedBCHExp_def]
  split_ifs with h'
  · exact absurd h' h
  · rfl

/-- The shortened binary BCH parity-check (syndrome) matrix of size
`shortenedBCHRows n₀ k × n₀` over `ZMod 2`, obtained by reindexing rows via `finProdFinEquiv` and
selecting the first `n₀` columns of `bchParityCheckMatrix (shortenedBCHAmbientExp n₀) k`. -/
noncomputable def shortenedBCHMatrix (n₀ k : ℕ) :
    Matrix (Fin (shortenedBCHRows n₀ k)) (Fin n₀) (ZMod 2) :=
  (bchParityCheckMatrix (shortenedBCHAmbientExp n₀) k).submatrix
    ((finCongr (shortenedBCHRows_eq_mul_ambientExp n₀ k)).trans finProdFinEquiv.symm)
    (Fin.castLE (le_two_pow_shortenedBCHAmbientExp_sub_one n₀))

/-- Definitional equation for `shortenedBCHMatrix`. -/
theorem shortenedBCHMatrix_def (n₀ k : ℕ) :
    shortenedBCHMatrix n₀ k =
      (bchParityCheckMatrix (shortenedBCHAmbientExp n₀) k).submatrix
        ((finCongr (shortenedBCHRows_eq_mul_ambientExp n₀ k)).trans finProdFinEquiv.symm)
        (Fin.castLE (le_two_pow_shortenedBCHAmbientExp_sub_one n₀)) := by
  rfl

/-- Entry formula for `shortenedBCHMatrix`. -/
@[simp, grind =]
theorem shortenedBCHMatrix_apply (n₀ k : ℕ) (i : Fin (shortenedBCHRows n₀ k)) (j : Fin n₀) :
    shortenedBCHMatrix n₀ k i j =
      bchParityCheckMatrix (shortenedBCHAmbientExp n₀) k
        (((finCongr (shortenedBCHRows_eq_mul_ambientExp n₀ k)).trans finProdFinEquiv.symm) i)
        (Fin.castLE (le_two_pow_shortenedBCHAmbientExp_sub_one n₀) j) := by
  rfl

private lemma spark_submatrix_row_equiv {m m' n R : Type*} [Semiring R] [Fintype n]
    (A : Matrix m n R) (e : m' ≃ m) : (A.submatrix e id).spark = A.spark := by
  refine le_antisymm ?_ ?_
  · refine Matrix.le_spark_iff.mpr fun x hx hAx ↦
      Matrix.spark_le_of_mulVec_eq_zero hx (funext fun i ↦ by
        simpa [Matrix.mulVec, dotProduct] using congr_fun hAx (e i))
  · refine Matrix.le_spark_iff.mpr fun x hx hAx ↦
      Matrix.spark_le_of_mulVec_eq_zero hx (funext fun i ↦ by
        simpa [Matrix.mulVec, dotProduct] using congr_fun hAx (e.symm i))

/-- **Shortened BCH spark bound**: the spark of `shortenedBCHMatrix n₀ k` strictly exceeds
`2 * k`. -/
theorem lt_spark_shortenedBCHMatrix (n₀ k : ℕ) :
    ((2 * k : ℕ) : ℕ∞) < (shortenedBCHMatrix n₀ k).spark := by
  let rowEq : Fin (shortenedBCHRows n₀ k) ≃ Fin k × Fin (shortenedBCHAmbientExp n₀) :=
    (finCongr (shortenedBCHRows_eq_mul_ambientExp n₀ k)).trans finProdFinEquiv.symm
  have hsub :
      shortenedBCHMatrix n₀ k =
        ((bchParityCheckMatrix (shortenedBCHAmbientExp n₀) k).submatrix id
          (Fin.castLE (le_two_pow_shortenedBCHAmbientExp_sub_one n₀))).submatrix rowEq id := by
    ext i j; simp [shortenedBCHMatrix_apply, rowEq]
  rw [hsub, spark_submatrix_row_equiv]
  exact (lt_spark_bchParityCheckMatrix (shortenedBCHAmbientExp n₀) k).trans_le
    (Matrix.le_spark_submatrix _
      (Fin.castLE_injective (le_two_pow_shortenedBCHAmbientExp_sub_one n₀)))

/-- **Syndrome-source injectivity**: `shortenedBCHMatrix n₀ k` assigns distinct syndromes to all
binary vectors of Hamming weight at most `k`. -/
theorem shortenedBCHMatrix_injective_on_hammingNorm_le {n₀ k : ℕ}
    {x₁ x₂ : Fin n₀ → ZMod 2} (hx₁ : hammingNorm x₁ ≤ k) (hx₂ : hammingNorm x₂ ≤ k)
    (hEq : shortenedBCHMatrix n₀ k *ᵥ x₁ = shortenedBCHMatrix n₀ k *ᵥ x₂) : x₁ = x₂ :=
  eq_of_two_mul_lt_spark_of_mulVec_eq (lt_spark_shortenedBCHMatrix n₀ k) hx₁ hx₂ hEq

/-- **Logarithmic row upper bound**: for `7 ≤ n₀` and `1 ≤ k`, the number of rows of
`shortenedBCHMatrix n₀ k` satisfies
`(shortenedBCHRows n₀ k : ℝ) < (4 / 3) * k * log₂(n₀ + 1)`. -/
theorem shortenedBCHRows_lt_four_thirds_mul_logb {n₀ k : ℕ} (hn₀ : 7 ≤ n₀) (hk : 1 ≤ k) :
    (shortenedBCHRows n₀ k : ℝ) < (4 / 3 : ℝ) * (k : ℝ) * Real.logb 2 ((n₀ : ℝ) + 1) := by
  have ht3 : 3 ≤ shortenedBCHExp n₀ := three_le_shortenedBCHExp hn₀
  set t := shortenedBCHExp n₀
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have ht_log : Real.logb 2 ((2 : ℝ) ^ t) = (t : ℝ) := by
    rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≠ 1)]
  by_cases hpow : n₀ + 1 = 2 ^ t
  · rw [shortenedBCHRows_of_add_one_eq_two_pow hpow, Nat.cast_mul]
    have hlog_eq : Real.logb 2 ((n₀ : ℝ) + 1) = (t : ℝ) := by
      have hn1 : (n₀ : ℝ) + 1 = (2 : ℝ) ^ t := by exact_mod_cast hpow
      rw [hn1, ht_log]
    rw [hlog_eq]
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
    nlinarith
  · rw [shortenedBCHRows_of_add_one_ne_two_pow hpow, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hle : 2 ^ t ≤ n₀ + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n₀)
    have hlt_nat : 2 ^ t < n₀ + 1 := lt_of_le_of_ne hle (Ne.symm hpow)
    have hlt_real : (2 : ℝ) ^ t < (n₀ : ℝ) + 1 := by exact_mod_cast hlt_nat
    have hlog_lt : (t : ℝ) < Real.logb 2 ((n₀ : ℝ) + 1) := by
      rw [← ht_log]
      exact Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hlt_real
    have ht_real : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht3
    have hstep1 : (k : ℝ) * ((t : ℝ) + 1) ≤ (4 / 3 : ℝ) * (k : ℝ) * (t : ℝ) := by nlinarith
    have hstep2 :
        (4 / 3 : ℝ) * (k : ℝ) * (t : ℝ) < (4 / 3 : ℝ) * (k : ℝ) * Real.logb 2 ((n₀ : ℝ) + 1) := by
      nlinarith
    exact hstep1.trans_lt hstep2

/-! ### Section 5: Concrete Non-Vacuity and Sharpness Witnesses -/

/-- Positive witness (`t = 3, k = 1`, length `7`): the all-ones word belongs to
`TauCeti.binaryBCHCode (bchPrimitiveUnit 3) 1`. -/
theorem ones_mem_binaryBCHCode_three_one :
    (fun _ : Fin 7 ↦ (1 : ZMod 2)) ∈ TauCeti.binaryBCHCode (bchPrimitiveUnit 3) 1 :=
  ones_mem_binaryBCHCode (orderOf_bchPrimitiveUnit (t := 3) (by decide)) (by decide)

/-- Positive witness (`t = 3, k = 1`): `bchParityCheckMatrix 3 1` has spark strictly greater than
`2`. -/
theorem two_lt_spark_bchParityCheckMatrix_three_one :
    (2 : ℕ∞) < (bchParityCheckMatrix 3 1).spark :=
  lt_spark_bchParityCheckMatrix 3 1

/-- Sharpness witness (`t = 3, k = 4 = 2 ^ (3 - 1)`): dropping `k < 2 ^ (t - 1)` invalidates
`ones_mem_binaryBCHCode`. -/
theorem ones_notMem_binaryBCHCode_three_four :
    (fun _ : Fin 7 ↦ (1 : ZMod 2)) ∉ TauCeti.binaryBCHCode (bchPrimitiveUnit 3) 4 :=
  ones_notMem_binaryBCHCode (t := 3) (k := 4) (by decide)
    (orderOf_bchPrimitiveUnit (t := 3) (by decide)) (by decide)

/-- Sharpness witness (`t = 3, k = 4`): when `k = 4 = 2 ^ (3 - 1)`,
`TauCeti.binaryBCHCode (bchPrimitiveUnit 3) 4` collapses to the zero code `⊥`. -/
theorem binaryBCHCode_three_four_eq_bot :
    TauCeti.binaryBCHCode (bchPrimitiveUnit 3) 4 = ⊥ :=
  binaryBCHCode_eq_bot_of_le (t := 3) (k := 4)
    (orderOf_bchPrimitiveUnit (t := 3) (by decide)) (by decide)

/-- Sharpness witness (`t = 3, k = 4`): dropping `k < 2 ^ (t - 1)` causes minimum Hamming distance
to vanish. -/
theorem hammingMinDist_binaryBCHCode_three_four :
    (TauCeti.binaryBCHCode (bchPrimitiveUnit 3) 4 : Set (Fin 7 → ZMod 2)).hammingMinDist = 0 := by
  rw [binaryBCHCode_three_four_eq_bot, Submodule.bot_coe, Set.hammingMinDist_singleton]

/-- Concrete shortened witness (`n₀ = 10, k = 2`): `10 + 1 = 11` is not a power of `2`, so
`shortenedBCHRows 10 2 = 2 * (3 + 1) = 8`. -/
theorem shortenedBCHRows_ten_two : shortenedBCHRows 10 2 = 8 := by
  rw [shortenedBCHRows_def]
  decide

/-- Concrete shortened witness (`n₀ = 10, k = 2`): `shortenedBCHMatrix 10 2` has spark strictly
greater than `4`. -/
theorem four_lt_spark_shortenedBCHMatrix_ten_two :
    (4 : ℕ∞) < (shortenedBCHMatrix 10 2).spark :=
  lt_spark_shortenedBCHMatrix 10 2

/-- Concrete shortened witness (`n₀ = 10, k = 2`): `(shortenedBCHRows 10 2 : ℝ) < (4 / 3) * 2 *
log₂ 11`. -/
theorem eight_lt_four_thirds_mul_two_mul_logb_eleven :
    ((shortenedBCHRows 10 2 : ℕ) : ℝ) < (4 / 3 : ℝ) * 2 * Real.logb 2 11 := by
  have h := shortenedBCHRows_lt_four_thirds_mul_logb (n₀ := 10) (k := 2) (by decide) (by decide)
  norm_num at h ⊢
  exact h

/-- Sharpness of `1 ≤ k` in `shortenedBCHRows_lt_four_thirds_mul_logb`: at `k = 0`, both sides
vanish and strict inequality fails. -/
theorem not_shortenedBCHRows_lt_four_thirds_mul_logb_zero_right (n₀ : ℕ) :
    ¬ ((shortenedBCHRows n₀ 0 : ℝ) < (4 / 3 : ℝ) * (0 : ℝ) * Real.logb 2 ((n₀ : ℝ) + 1)) := by
  simp [shortenedBCHRows_def]

end InformationTheory
