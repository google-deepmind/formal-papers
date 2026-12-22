/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.InformationTheory.Coding.Binary.Basic
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import Mathlib.Tactic.FinCases

/-!
# Per-Coordinate Complete Weight Enumerator and MacWilliams Identity

This module defines the per-coordinate complete weight enumerator of a binary linear code
`C : TauCeti.LinearCode (ZMod 2) ι` with coordinate weights `x y : ι → R` over an arbitrary
commutative ring `R`, relates it to `Set.weightEnumerator`, and proves both the division-free and
normalized per-coordinate binary MacWilliams identities. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Per-coordinate complete weight enumerator**:
   `∑ v ∈ Finset.univ.filter (· ∈ C), ∏ i : ι, if v i = 0 then x i else y i`, together with
   its subtype and exponent evaluations, boundary evaluations (`⊥`, `⊤`, `y = 0`, `y = x`, and
   `(1, 1)`), and specialization to `Set.weightEnumerator`.
2. **Coordinate product expansion and binary dual orthogonality**:
   expansion of `∏ i, (x i + (-1 : R) ^ (u i).val * y i)` over all binary words `v : ι → ZMod 2`,
   and dual orthogonality over any commutative ring `R` (without domain or characteristic
   restrictions) via `C = C.euclideanDual.euclideanDual` and `Finset.sum_involution`.
3. **Per-coordinate MacWilliams identity and elementary specializations**:
   division-free identities over any `CommRing R`, normalized identities over any
   characteristic-zero field `K`, specialization to `Set.weightEnumerator`, and explicit formulas
   for the binary repetition and single-parity-check codes.
4. **Concrete checks**: explicit evaluations and MacWilliams checks for
   `TauCeti.repetitionCode (ZMod 2) (Fin 3)` against
   `TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)`, and for `⊥` against `⊤` over `Fin 2`.

## Main definitions

* `InformationTheory.perCoordWeightEnumerator`: per-coordinate complete weight enumerator of a
  binary linear code `C : TauCeti.LinearCode (ZMod 2) ι` at weights `x, y : ι → R`.

## Main results

* `InformationTheory.perCoordWeightEnumerator_def`,
  `InformationTheory.perCoordWeightEnumerator_eq_sum_subtype`,
  `InformationTheory.perCoordWeightEnumerator_eq_pow_sum`: definitional, subtype, and
  exponent-lifted evaluations of `perCoordWeightEnumerator`.
* `InformationTheory.perCoordWeightEnumerator_bot`,
  `InformationTheory.perCoordWeightEnumerator_top`,
  `InformationTheory.perCoordWeightEnumerator_zero_right`,
  `InformationTheory.perCoordWeightEnumerator_diag`,
  `InformationTheory.perCoordWeightEnumerator_eval_one`,
  `InformationTheory.perCoordWeightEnumerator_const_eq_weightEnumerator`,
  `InformationTheory.perCoordWeightEnumerator_X_eq_weightEnumerator`: boundary evaluations and
  specialization to `Set.weightEnumerator`.
* `InformationTheory.prod_add_neg_one_pow_mul`,
  `InformationTheory.sum_neg_one_pow_dotProduct_euclideanDual`,
  `InformationTheory.sum_neg_one_pow_dotProduct`: product expansion and ring-general binary dual
  orthogonality.
* `InformationTheory.natCard_euclideanDual_mul_perCoordWeightEnumerator`,
  `InformationTheory.natCard_mul_perCoordWeightEnumerator_euclideanDual`,
  `InformationTheory.perCoordWeightEnumerator_eq_inv_card_mul`,
  `InformationTheory.perCoordWeightEnumerator_euclideanDual_eq_inv_card_mul`,
  `InformationTheory.natCard_euclideanDual_mul_aeval_weightEnumerator`: division-free and normalized
  per-coordinate MacWilliams identities and homogeneous specialization.
* `InformationTheory.perCoordWeightEnumerator_repetitionCode`,
  `InformationTheory.two_mul_perCoordWeightEnumerator_singleParityCheckCode`,
  `InformationTheory.perCoordWeightEnumerator_repetitionCode_fin_three`,
  `InformationTheory.perCoordWeightEnumerator_singleParityCheckCode_fin_three`,
  `InformationTheory.macWilliams_witness_repetition_spc_fin_three`,
  `InformationTheory.macWilliams_witness_bot_top_fin_two`: repetition and single-parity-check
  formulas and concrete length-`2` and length-`3` checks.

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes* (1977),
  North-Holland Mathematical Library 16, Chapter 5, §§2 and 6, ISBN 0-444-85193-3.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes* (2003), Cambridge University
  Press, Cambridge, §§1.2--1.4, §7.2, and §7.9, ISBN 978-0-521-78280-7.
* Mohammad Rowshan, *Bias-Aware BP Decoding of Quantum Codes via Directional Degeneracy*,
  arXiv:2601.07240 (2026) (source licensed under CC BY 4.0).

## Tags

complete weight enumerator, per-coordinate weight enumerator, MacWilliams identity,
binary linear code, Euclidean dual
-/

public section

namespace InformationTheory

open Finset Matrix

/-! ### 1. Per-coordinate complete weight enumerator and API -/

section Definition

variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- The per-coordinate complete weight enumerator of a binary linear code `C`, assigning weight
`x i` to coordinate `i` when `v i = 0` and `y i` when `v i = 1`. -/
@[expose]
noncomputable def perCoordWeightEnumerator (C : TauCeti.LinearCode (ZMod 2) ι)
    (x y : ι → R) : R := by
  classical
  exact ∑ v ∈ Finset.univ.filter (· ∈ C), ∏ i : ι, if v i = 0 then x i else y i

/-- Definitional expansion of `perCoordWeightEnumerator` as a filtered sum over `ι → ZMod 2`. -/
theorem perCoordWeightEnumerator_def [DecidableEq ι] (C : TauCeti.LinearCode (ZMod 2) ι)
    [DecidablePred (· ∈ C)] (x y : ι → R) :
    perCoordWeightEnumerator C x y =
      ∑ v ∈ Finset.univ.filter (· ∈ C), ∏ i : ι, if v i = 0 then x i else y i := by
  classical
  unfold perCoordWeightEnumerator
  congr 1
  ext v
  simp

/-- The per-coordinate complete weight enumerator expressed as a sum over the subtype `C`. -/
theorem perCoordWeightEnumerator_eq_sum_subtype (C : TauCeti.LinearCode (ZMod 2) ι) [Fintype C]
    (x y : ι → R) :
    perCoordWeightEnumerator C x y =
      ∑ v : C, ∏ i : ι, if (v : ι → ZMod 2) i = 0 then x i else y i := by
  classical
  rw [perCoordWeightEnumerator_def]
  exact Finset.sum_subtype (Finset.univ.filter (· ∈ C)) (fun v ↦ by simp)
    (fun v ↦ ∏ i : ι, if v i = 0 then x i else y i)

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The per-coordinate complete weight enumerator written with coordinatewise integer-lifted
exponents `1 - (v i).val` and `(v i).val`. -/
theorem perCoordWeightEnumerator_eq_pow_sum (C : TauCeti.LinearCode (ZMod 2) ι) [Fintype C]
    (x y : ι → R) :
    perCoordWeightEnumerator C x y =
      ∑ v : C,
        ∏ i : ι, x i ^ (1 - ((v : ι → ZMod 2) i).val) * y i ^ ((v : ι → ZMod 2) i).val := by
  rw [perCoordWeightEnumerator_eq_sum_subtype]
  refine sum_congr rfl fun v _ ↦ prod_congr rfl fun i _ ↦ ?_
  rcases zmod2_cases ((v : ι → ZMod 2) i) with h | h <;>
    simp [h, ZMod.val_zero, ZMod.val_one]

/-- The zero code has per-coordinate complete weight enumerator `∏ i, x i`. -/
@[simp]
theorem perCoordWeightEnumerator_bot (x y : ι → R) :
    perCoordWeightEnumerator (⊥ : TauCeti.LinearCode (ZMod 2) ι) x y = ∏ i : ι, x i := by
  classical
  rw [perCoordWeightEnumerator_def]
  have hfilt :
      Finset.univ.filter (· ∈ (⊥ : TauCeti.LinearCode (ZMod 2) ι)) =
        ({0} : Finset (ι → ZMod 2)) := by
    ext v
    simp
  rw [hfilt, sum_singleton]
  simp

/-- The whole word space `ι → ZMod 2` has per-coordinate complete weight enumerator
`∏ i, (x i + y i)`. -/
@[simp]
theorem perCoordWeightEnumerator_top (x y : ι → R) :
    perCoordWeightEnumerator (⊤ : TauCeti.LinearCode (ZMod 2) ι) x y = ∏ i : ι, (x i + y i) := by
  classical
  rw [perCoordWeightEnumerator_def]
  have hfilt :
      Finset.univ.filter (· ∈ (⊤ : TauCeti.LinearCode (ZMod 2) ι)) =
        (Finset.univ : Finset (ι → ZMod 2)) := by
    ext v
    simp
  rw [hfilt, ← Fintype.prod_sum (fun i (a : ZMod 2) ↦ if a = 0 then x i else y i)]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [(by decide : (Finset.univ : Finset (ZMod 2)) = {0, 1}), sum_pair (by decide)]
  simp

/-- Setting the nonzero-coordinate weights `y` to zero isolates the zero codeword. -/
theorem perCoordWeightEnumerator_zero_right (C : TauCeti.LinearCode (ZMod 2) ι) (x : ι → R) :
    perCoordWeightEnumerator C x 0 = ∏ i : ι, x i := by
  classical
  rw [perCoordWeightEnumerator_def, sum_eq_single 0]
  · simp
  · intro v _ hv0
    obtain ⟨i₀, hi₀⟩ : ∃ i : ι, v i ≠ 0 := Function.ne_iff.mp hv0
    exact prod_eq_zero (mem_univ i₀) (by simp [hi₀])
  · intro h0
    exact absurd (mem_filter.mpr ⟨mem_univ 0, C.zero_mem⟩) h0

/-- On the diagonal `y = x`, the per-coordinate complete weight enumerator equals
`Nat.card C * ∏ i, x i`. -/
theorem perCoordWeightEnumerator_diag (C : TauCeti.LinearCode (ZMod 2) ι) (x : ι → R) :
    perCoordWeightEnumerator C x x = (Nat.card C : R) * ∏ i : ι, x i := by
  classical
  let _ : Fintype C := .ofFinite C
  rw [perCoordWeightEnumerator_eq_sum_subtype]
  simp_rw [ite_self, sum_const, card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

/-- Evaluating the per-coordinate complete weight enumerator at `(1, 1)` returns the cardinality
of the code. -/
theorem perCoordWeightEnumerator_eval_one (C : TauCeti.LinearCode (ZMod 2) ι) :
    perCoordWeightEnumerator C (1 : ι → R) 1 = Nat.card C := by
  simpa using perCoordWeightEnumerator_diag C (1 : ι → R)

/-- Specializing the per-coordinate complete weight enumerator to constant coordinate weights
`x = fun _ ↦ X₀` and `y = fun _ ↦ X₁` recovers the evaluation of `TauCeti`'s homogeneous Hamming
weight enumerator `Set.weightEnumerator` at `(X₀, X₁)`. -/
theorem perCoordWeightEnumerator_const_eq_weightEnumerator (C : TauCeti.LinearCode (ZMod 2) ι)
    (X₀ X₁ : R) :
    perCoordWeightEnumerator C (fun _ ↦ X₀) (fun _ ↦ X₁) =
      MvPolynomial.aeval ![X₀, X₁] (C : Set (ι → ZMod 2)).weightEnumerator := by
  classical
  rw [perCoordWeightEnumerator_def,
    Set.weightEnumerator_eq_sum (Set.toFinite (C : Set (ι → ZMod 2)))]
  have hfin :
      (Set.toFinite (C : Set (ι → ZMod 2))).toFinset = Finset.univ.filter (· ∈ C) := by
    ext v
    simp
  rw [hfin, map_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [TauCeti.prod_ite_eq_zero_eq_pow_mul_pow_hammingNorm]
  simp

/-- Evaluating `perCoordWeightEnumerator` at the coordinate-independent polynomial variables
`(X 0, X 1)` in `MvPolynomial (Fin 2) ℤ` equals `(C : Set (ι → ZMod 2)).weightEnumerator`. -/
theorem perCoordWeightEnumerator_X_eq_weightEnumerator (C : TauCeti.LinearCode (ZMod 2) ι) :
    perCoordWeightEnumerator C (fun _ ↦ (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ))
        (fun _ ↦ MvPolynomial.X 1) =
      (C : Set (ι → ZMod 2)).weightEnumerator := by
  rw [perCoordWeightEnumerator_const_eq_weightEnumerator]
  have hvec : (![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ), MvPolynomial.X 1] :
      Fin 2 → MvPolynomial (Fin 2) ℤ) = MvPolynomial.X := by
    ext i
    fin_cases i <;> rfl
  rw [hvec]
  exact DFunLike.congr_fun (MvPolynomial.aeval_X_left (R := ℤ) (σ := Fin 2)) _

end Definition

/-! ### 2. Coordinate product expansion and binary dual orthogonality -/

section Orthogonality

private lemma neg_one_pow_val_add {R : Type*} [Ring R] (a b : ZMod 2) :
    (-1 : R) ^ (a + b).val = (-1 : R) ^ a.val * (-1 : R) ^ b.val := by
  have h11 : (1 + 1 : ZMod 2).val = 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [ZMod.val_zero, ZMod.val_one, h11]

private lemma neg_one_pow_val_sum {ι R : Type*} [CommRing R] (s : Finset ι)
    (f : ι → ZMod 2) :
    (-1 : R) ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, (-1 : R) ^ (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha, neg_one_pow_val_add, ih]

private lemma neg_one_pow_val_mul {R : Type*} [Ring R] (a b : ZMod 2) :
    (-1 : R) ^ (a * b).val = if b = 0 then 1 else (-1 : R) ^ a.val := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [ZMod.val_zero, ZMod.val_one]

/-- Expanding the coordinatewise product `∏ i, (x i + (-1)^(u i).val * y i)` over any commutative
ring `R` yields the signed sum over all binary words `v : ι → ZMod 2` with sign
`(-1)^(u ⬝ᵥ v).val`. -/
theorem prod_add_neg_one_pow_mul {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (u : ι → ZMod 2) (x y : ι → R) :
    ∏ i : ι, (x i + (-1 : R) ^ (u i).val * y i) =
      ∑ v : ι → ZMod 2,
        (-1 : R) ^ (u ⬝ᵥ v).val * ∏ i : ι, if v i = 0 then x i else y i := by
  have hcoord (i : ι) :
      x i + (-1 : R) ^ (u i).val * y i =
        ∑ a : ZMod 2, (-1 : R) ^ (u i * a).val * if a = 0 then x i else y i := by
    rw [(by decide : (Finset.univ : Finset (ZMod 2)) = {0, 1}), sum_pair (by decide),
      neg_one_pow_val_mul, neg_one_pow_val_mul]
    simp
  simp_rw [hcoord]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [prod_mul_distrib, ← neg_one_pow_val_sum Finset.univ (fun i ↦ u i * v i)]
  rfl

/-- Binary Euclidean dual orthogonality over **any** commutative ring `R` (with no domain or
characteristic assumptions): summing `(-1)^(u ⬝ᵥ v).val` over `u ∈ C.euclideanDual` gives
`Nat.card C.euclideanDual` if `v ∈ C` and `0` otherwise. -/
theorem sum_neg_one_pow_dotProduct_euclideanDual {ι R : Type*} [Fintype ι] [CommRing R]
    (C : TauCeti.LinearCode (ZMod 2) ι) [Fintype C.euclideanDual] [DecidablePred (· ∈ C)]
    (v : ι → ZMod 2) :
    ∑ u : C.euclideanDual, (-1 : R) ^ ((u : ι → ZMod 2) ⬝ᵥ v).val =
      if v ∈ C then (Nat.card C.euclideanDual : R) else 0 := by
  split_ifs with hv
  · have hterm : ∀ u : C.euclideanDual, (-1 : R) ^ ((u : ι → ZMod 2) ⬝ᵥ v).val = 1 := by
      intro u
      have hdot : (u : ι → ZMod 2) ⬝ᵥ v = 0 := Submodule.mem_euclideanDual'.mp u.property v hv
      simp [hdot]
    simp only [hterm, sum_const, card_univ, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card]
  · have hvdual : v ∉ C.euclideanDual.euclideanDual := by
      rwa [Submodule.euclideanDual_euclideanDual]
    rw [Submodule.mem_euclideanDual] at hvdual
    push Not at hvdual
    obtain ⟨u₀, hu₀, hdot0⟩ := hvdual
    have hdot1 : u₀ ⬝ᵥ v = 1 :=
      (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) (u₀ ⬝ᵥ v) hdot0
    let g : C.euclideanDual → C.euclideanDual := fun u ↦ u + ⟨u₀, hu₀⟩
    refine Finset.sum_involution (fun u _ ↦ g u) ?_ ?_ (fun _ _ ↦ Finset.mem_univ _) ?_
    · intro u _
      have hadd : (g u : ι → ZMod 2) ⬝ᵥ v = (u : ι → ZMod 2) ⬝ᵥ v + 1 := by
        simp [g, add_dotProduct, hdot1]
      rw [hadd, neg_one_pow_val_add]
      simp [ZMod.val_one]
    · intro u _ _ hgu
      have h0 : (⟨u₀, hu₀⟩ : C.euclideanDual) = 0 := by
        simpa [g] using hgu
      have hu0 : u₀ = 0 := congrArg Subtype.val h0
      simp [hu0] at hdot0
    · intro u _
      apply Subtype.ext
      ext i
      simp only [g, Submodule.coe_add, Pi.add_apply]
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- Primal-side binary orthogonality over any commutative ring `R`: summing `(-1)^(u ⬝ᵥ v).val`
over `u ∈ C` gives `Nat.card C` when `v ∈ C.euclideanDual` and `0` otherwise. -/
theorem sum_neg_one_pow_dotProduct {ι R : Type*} [Fintype ι] [CommRing R]
    (C : TauCeti.LinearCode (ZMod 2) ι) [Fintype C] [DecidablePred (· ∈ C.euclideanDual)]
    (v : ι → ZMod 2) :
    ∑ u : C, (-1 : R) ^ ((u : ι → ZMod 2) ⬝ᵥ v).val =
      if v ∈ C.euclideanDual then (Nat.card C : R) else 0 := by
  classical
  let _ : Fintype C.euclideanDual.euclideanDual := .ofFinite _
  let e : C ≃ C.euclideanDual.euclideanDual :=
    Equiv.subtypeEquivRight fun _ ↦ by rw [Submodule.euclideanDual_euclideanDual]
  have hsum :
      (∑ u : C, (-1 : R) ^ ((u : ι → ZMod 2) ⬝ᵥ v).val) =
        ∑ u : C.euclideanDual.euclideanDual, (-1 : R) ^ ((u : ι → ZMod 2) ⬝ᵥ v).val :=
    Fintype.sum_equiv e (fun u ↦ (-1 : R) ^ ((u : ι → ZMod 2) ⬝ᵥ v).val)
      (fun u ↦ (-1 : R) ^ ((u : ι → ZMod 2) ⬝ᵥ v).val) (fun _ ↦ rfl)
  rw [hsum, sum_neg_one_pow_dotProduct_euclideanDual C.euclideanDual v]
  congr 1
  exact congrArg Nat.cast (Nat.card_congr e.symm)

end Orthogonality

/-! ### 3. Per-coordinate MacWilliams identities and specializations -/

section MacWilliams

/-- **Division-free per-coordinate MacWilliams identity** over any commutative ring `R`:
`Nat.card C.euclideanDual * perCoordWeightEnumerator C x y` equals the sum over dual codewords
`u ∈ C.euclideanDual` of `∏ i, (x i + (-1)^(u i).val * y i)`. -/
theorem natCard_euclideanDual_mul_perCoordWeightEnumerator {ι R : Type*} [Fintype ι] [CommRing R]
    (C : TauCeti.LinearCode (ZMod 2) ι) [Fintype C.euclideanDual] (x y : ι → R) :
    (Nat.card C.euclideanDual : R) * perCoordWeightEnumerator C x y =
      ∑ u : C.euclideanDual, ∏ i : ι, (x i + (-1 : R) ^ ((u : ι → ZMod 2) i).val * y i) := by
  classical
  symm
  calc
    ∑ u : C.euclideanDual, ∏ i : ι, (x i + (-1 : R) ^ ((u : ι → ZMod 2) i).val * y i)
        = ∑ u : C.euclideanDual, ∑ v : ι → ZMod 2,
            (-1 : R) ^ ((u : ι → ZMod 2) ⬝ᵥ v).val *
              ∏ i : ι, (if v i = 0 then x i else y i) := by
          refine sum_congr rfl fun u _ ↦ prod_add_neg_one_pow_mul (u : ι → ZMod 2) x y
    _ = ∑ v : ι → ZMod 2,
          (∑ u : C.euclideanDual, (-1 : R) ^ ((u : ι → ZMod 2) ⬝ᵥ v).val) *
            ∏ i : ι, (if v i = 0 then x i else y i) := by
          rw [sum_comm]
          refine sum_congr rfl fun v _ ↦ by rw [← sum_mul]
    _ = ∑ v : ι → ZMod 2,
          (if v ∈ C then (Nat.card C.euclideanDual : R) else 0) *
            ∏ i : ι, (if v i = 0 then x i else y i) := by
          refine sum_congr rfl fun v _ ↦ by
            rw [sum_neg_one_pow_dotProduct_euclideanDual C v]
    _ = (Nat.card C.euclideanDual : R) * perCoordWeightEnumerator C x y := by
          simp_rw [ite_mul, zero_mul]
          rw [← sum_filter, ← mul_sum, ← perCoordWeightEnumerator_def]

/-- **Dual division-free per-coordinate MacWilliams identity** over any commutative ring `R`:
`Nat.card C * perCoordWeightEnumerator C.euclideanDual x y` equals the sum over `u ∈ C` of
`∏ i, (x i + (-1)^(u i).val * y i)`. -/
theorem natCard_mul_perCoordWeightEnumerator_euclideanDual {ι R : Type*} [Fintype ι] [CommRing R]
    (C : TauCeti.LinearCode (ZMod 2) ι) [Fintype C] (x y : ι → R) :
    (Nat.card C : R) * perCoordWeightEnumerator C.euclideanDual x y =
      ∑ u : C, ∏ i : ι, (x i + (-1 : R) ^ ((u : ι → ZMod 2) i).val * y i) := by
  classical
  let _ : Fintype C.euclideanDual.euclideanDual := .ofFinite _
  let e : C ≃ C.euclideanDual.euclideanDual :=
    Equiv.subtypeEquivRight fun _ ↦ by rw [Submodule.euclideanDual_euclideanDual]
  have h := natCard_euclideanDual_mul_perCoordWeightEnumerator C.euclideanDual x y
  have hcard : (Nat.card C : R) = (Nat.card C.euclideanDual.euclideanDual : R) :=
    congrArg Nat.cast (Nat.card_congr e)
  have hsum :
      (∑ u : C.euclideanDual.euclideanDual,
          ∏ i : ι, (x i + (-1 : R) ^ ((u : ι → ZMod 2) i).val * y i)) =
        ∑ u : C, ∏ i : ι, (x i + (-1 : R) ^ ((u : ι → ZMod 2) i).val * y i) :=
    (Fintype.sum_equiv e
      (fun u ↦ ∏ i : ι, (x i + (-1 : R) ^ ((u : ι → ZMod 2) i).val * y i))
      (fun u ↦ ∏ i : ι, (x i + (-1 : R) ^ ((u : ι → ZMod 2) i).val * y i))
      (fun _ ↦ rfl)).symm
  rw [hcard, h, hsum]

/-- **Normalized per-coordinate MacWilliams identity** over any field `K` of characteristic zero:
`perCoordWeightEnumerator C x y` equals `(Nat.card C.euclideanDual)⁻¹` times the dual MacWilliams
sum. -/
theorem perCoordWeightEnumerator_eq_inv_card_mul {ι K : Type*} [Fintype ι] [Field K] [CharZero K]
    (C : TauCeti.LinearCode (ZMod 2) ι) [Fintype C.euclideanDual] (x y : ι → K) :
    perCoordWeightEnumerator C x y =
      (Nat.card C.euclideanDual : K)⁻¹ *
        ∑ u : C.euclideanDual, ∏ i : ι, (x i + (-1 : K) ^ ((u : ι → ZMod 2) i).val * y i) := by
  have hne : (Nat.card C.euclideanDual : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hmul := congrArg (fun z : K ↦ (Nat.card C.euclideanDual : K)⁻¹ * z)
    (natCard_euclideanDual_mul_perCoordWeightEnumerator C x y)
  simpa only [← mul_assoc, inv_mul_cancel₀ hne, one_mul] using hmul

/-- **Dual normalized per-coordinate MacWilliams identity** over any field `K` of characteristic
zero. -/
theorem perCoordWeightEnumerator_euclideanDual_eq_inv_card_mul {ι K : Type*} [Fintype ι]
    [Field K] [CharZero K] (C : TauCeti.LinearCode (ZMod 2) ι) [Fintype C] (x y : ι → K) :
    perCoordWeightEnumerator C.euclideanDual x y =
      (Nat.card C : K)⁻¹ *
        ∑ u : C, ∏ i : ι, (x i + (-1 : K) ^ ((u : ι → ZMod 2) i).val * y i) := by
  have hne : (Nat.card C : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hmul := congrArg (fun z : K ↦ (Nat.card C : K)⁻¹ * z)
    (natCard_mul_perCoordWeightEnumerator_euclideanDual C x y)
  simpa only [← mul_assoc, inv_mul_cancel₀ hne, one_mul] using hmul

/-- Specializing the division-free per-coordinate MacWilliams identity to constant weights
`x = fun _ ↦ X₀` and `y = fun _ ↦ X₁` recovers the evaluated classical binary MacWilliams identity
for `Set.weightEnumerator` over any commutative ring `R`. -/
theorem natCard_euclideanDual_mul_aeval_weightEnumerator {ι R : Type*} [Fintype ι] [CommRing R]
    (C : TauCeti.LinearCode (ZMod 2) ι) (X₀ X₁ : R) :
    (Nat.card C.euclideanDual : R) *
        MvPolynomial.aeval ![X₀, X₁] (C : Set (ι → ZMod 2)).weightEnumerator =
      MvPolynomial.aeval ![X₀ + X₁, X₀ - X₁]
        (C.euclideanDual : Set (ι → ZMod 2)).weightEnumerator := by
  classical
  let _ : Fintype C.euclideanDual := .ofFinite _
  rw [← perCoordWeightEnumerator_const_eq_weightEnumerator,
    natCard_euclideanDual_mul_perCoordWeightEnumerator,
    ← perCoordWeightEnumerator_const_eq_weightEnumerator,
    perCoordWeightEnumerator_eq_sum_subtype]
  refine sum_congr rfl fun u _ ↦ prod_congr rfl fun i _ ↦ ?_
  rcases zmod2_cases ((u : ι → ZMod 2) i) with h | h <;>
    simp [h, ZMod.val_zero, ZMod.val_one, sub_eq_add_neg]

private lemma filter_mem_repetitionCode_zmod2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    [DecidablePred (· ∈ TauCeti.repetitionCode (ZMod 2) ι)] :
    Finset.univ.filter (· ∈ TauCeti.repetitionCode (ZMod 2) ι) =
      ({(0 : ι → ZMod 2), 1} : Finset (ι → ZMod 2)) := by
  ext v
  simp only [mem_filter, mem_univ, true_and, TauCeti.mem_repetitionCode, mem_insert,
    mem_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    fin_cases a
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- For any nonempty finite coordinate type `ι`, the binary repetition code has per-coordinate
complete weight enumerator `(∏ i, x i) + ∏ i, y i`. -/
theorem perCoordWeightEnumerator_repetitionCode {ι R : Type*} [Fintype ι] [Nonempty ι]
    [CommRing R] (x y : ι → R) :
    perCoordWeightEnumerator (TauCeti.repetitionCode (ZMod 2) ι) x y =
      (∏ i : ι, x i) + ∏ i : ι, y i := by
  classical
  rw [perCoordWeightEnumerator_def, filter_mem_repetitionCode_zmod2,
    sum_pair (zero_ne_one : (0 : ι → ZMod 2) ≠ 1)]
  simp

/-- Over any commutative ring `R`, twice the per-coordinate complete weight enumerator of the
binary single-parity-check code equals `(∏ i, (x i + y i)) + ∏ i, (x i - y i)`. -/
theorem two_mul_perCoordWeightEnumerator_singleParityCheckCode {ι R : Type*} [Fintype ι]
    [CommRing R] (x y : ι → R) :
    (2 : R) * perCoordWeightEnumerator (TauCeti.singleParityCheckCode (ZMod 2) ι) x y =
      (∏ i : ι, (x i + y i)) + ∏ i : ι, (x i - y i) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hι =>
    simp only [TauCeti.singleParityCheckCode_eq_top_of_isEmpty, perCoordWeightEnumerator_top,
      Fintype.prod_empty, mul_one]
    ring
  | inr hι =>
    let C := TauCeti.repetitionCode (ZMod 2) ι
    let _ : Fintype C := .ofFinite C
    have hcard : Nat.card C = 2 := by
      rw [TauCeti.natCard_repetitionCode, Nat.card_zmod]
    have hmac := natCard_mul_perCoordWeightEnumerator_euclideanDual C x y
    rw [TauCeti.euclideanDual_repetitionCode, hcard, Nat.cast_ofNat] at hmac
    rw [hmac]
    have hsub :
        (∑ u : C, ∏ i : ι, (x i + (-1 : R) ^ ((u : ι → ZMod 2) i).val * y i)) =
          ∑ u ∈ Finset.univ.filter (· ∈ C),
            ∏ i : ι, (x i + (-1 : R) ^ (u i).val * y i) :=
      (Finset.sum_subtype (Finset.univ.filter (· ∈ C)) (fun v ↦ by simp)
        (fun v ↦ ∏ i : ι, (x i + (-1 : R) ^ (v i).val * y i))).symm
    rw [hsub, filter_mem_repetitionCode_zmod2, sum_pair (zero_ne_one : (0 : ι → ZMod 2) ≠ 1)]
    simp [ZMod.val_zero, ZMod.val_one, sub_eq_add_neg]

end MacWilliams

/-! ### 4. Concrete witnesses -/

section Witnesses

/-- On `Fin 3`, the binary repetition code has per-coordinate complete weight enumerator
`x 0 * x 1 * x 2 + y 0 * y 1 * y 2`. -/
theorem perCoordWeightEnumerator_repetitionCode_fin_three {R : Type*} [CommRing R]
    (x y : Fin 3 → R) :
    perCoordWeightEnumerator (TauCeti.repetitionCode (ZMod 2) (Fin 3)) x y =
      x 0 * x 1 * x 2 + y 0 * y 1 * y 2 := by
  rw [perCoordWeightEnumerator_repetitionCode, Fin.prod_univ_three, Fin.prod_univ_three]

/-- On `Fin 3`, the binary single-parity-check code has explicit 4-term per-coordinate complete
weight enumerator `x 0 * x 1 * x 2 + x 0 * y 1 * y 2 + y 0 * x 1 * y 2 + y 0 * y 1 * x 2`. -/
theorem perCoordWeightEnumerator_singleParityCheckCode_fin_three {R : Type*} [CommRing R]
    (x y : Fin 3 → R) :
    perCoordWeightEnumerator (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)) x y =
      x 0 * x 1 * x 2 + x 0 * y 1 * y 2 + y 0 * x 1 * y 2 + y 0 * y 1 * x 2 := by
  classical
  rw [perCoordWeightEnumerator_def]
  have hfilt :
      Finset.univ.filter (· ∈ TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)) =
        ({![0, 0, 0], ![0, 1, 1], ![1, 0, 1], ![1, 1, 0]} : Finset (Fin 3 → ZMod 2)) := by
    ext v
    simp only [mem_filter, mem_univ, true_and, TauCeti.mem_singleParityCheckCode,
      Fin.sum_univ_three, mem_insert, mem_singleton]
    constructor
    · intro hsum
      have h' : ∀ a b c : ZMod 2, a + b + c = 0 →
          (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 1) ∨
            (a = 1 ∧ b = 0 ∧ c = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 0) := by
        decide
      rcases h' (v 0) (v 1) (v 2) hsum with
        ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · left; funext i; fin_cases i <;> assumption
      · right; left; funext i; fin_cases i <;> assumption
      · right; right; left; funext i; fin_cases i <;> assumption
      · right; right; right; funext i; fin_cases i <;> assumption
    · rintro (rfl | rfl | rfl | rfl) <;> decide
  rw [hfilt, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num
  ring

/-- Concrete MacWilliams witnesses for the `[3, 1, 3]_2` repetition code and its `[3, 2, 2]_2`
single-parity-check dual over any commutative ring `R` and normalized over `ℚ`. -/
theorem macWilliams_witness_repetition_spc_fin_three :
    (∀ {R : Type} [CommRing R] (x y : Fin 3 → R),
      (4 : R) * perCoordWeightEnumerator (TauCeti.repetitionCode (ZMod 2) (Fin 3)) x y =
        (x 0 + y 0) * (x 1 + y 1) * (x 2 + y 2) +
          (x 0 + y 0) * (x 1 - y 1) * (x 2 - y 2) +
          (x 0 - y 0) * (x 1 + y 1) * (x 2 - y 2) +
          (x 0 - y 0) * (x 1 - y 1) * (x 2 + y 2)) ∧
    (∀ {R : Type} [CommRing R] (x y : Fin 3 → R),
      (2 : R) * perCoordWeightEnumerator (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)) x y =
        (x 0 + y 0) * (x 1 + y 1) * (x 2 + y 2) +
          (x 0 - y 0) * (x 1 - y 1) * (x 2 - y 2)) ∧
    (∀ (x y : Fin 3 → ℚ),
      let C := TauCeti.repetitionCode (ZMod 2) (Fin 3)
      by classical exact
        perCoordWeightEnumerator C x y =
          (Nat.card C.euclideanDual : ℚ)⁻¹ *
            ∑ u : C.euclideanDual,
              ∏ i : Fin 3, (x i + (-1 : ℚ) ^ ((u : Fin 3 → ZMod 2) i).val * y i) ∧
        (Nat.card C.euclideanDual : ℚ) = 4 ∧
        perCoordWeightEnumerator C x y = x 0 * x 1 * x 2 + y 0 * y 1 * y 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ x y
    rw [perCoordWeightEnumerator_repetitionCode_fin_three]
    ring
  · intro R _ x y
    rw [perCoordWeightEnumerator_singleParityCheckCode_fin_three]
    ring
  · intro x y
    classical
    let C := TauCeti.repetitionCode (ZMod 2) (Fin 3)
    have hcard : (Nat.card C.euclideanDual : ℚ) = 4 := by
      rw [TauCeti.euclideanDual_repetitionCode (ZMod 2) (Fin 3),
        TauCeti.natCard_singleParityCheckCode, Nat.card_zmod, Fintype.card_fin]
      norm_num
    exact ⟨perCoordWeightEnumerator_eq_inv_card_mul C x y, hcard,
      perCoordWeightEnumerator_repetitionCode_fin_three x y⟩

/-- Concrete MacWilliams witnesses for `⊥` and `⊤` over `Fin 2` in any commutative ring `R` and
normalized over `ℚ`. -/
theorem macWilliams_witness_bot_top_fin_two :
    (∀ {R : Type} [CommRing R] (x y : Fin 2 → R),
      perCoordWeightEnumerator (⊥ : TauCeti.LinearCode (ZMod 2) (Fin 2)) x y = x 0 * x 1 ∧
      perCoordWeightEnumerator (⊤ : TauCeti.LinearCode (ZMod 2) (Fin 2)) x y =
        (x 0 + y 0) * (x 1 + y 1) ∧
      (4 : R) * perCoordWeightEnumerator (⊥ : TauCeti.LinearCode (ZMod 2) (Fin 2)) x y =
        (x 0 + y 0) * (x 1 + y 1) + (x 0 + y 0) * (x 1 - y 1) +
          (x 0 - y 0) * (x 1 + y 1) + (x 0 - y 0) * (x 1 - y 1)) ∧
    (∀ (x y : Fin 2 → ℚ),
      let C := (⊥ : TauCeti.LinearCode (ZMod 2) (Fin 2))
      by classical exact
        perCoordWeightEnumerator C x y =
          (Nat.card C.euclideanDual : ℚ)⁻¹ *
            ∑ u : C.euclideanDual,
              ∏ i : Fin 2, (x i + (-1 : ℚ) ^ ((u : Fin 2 → ZMod 2) i).val * y i) ∧
        perCoordWeightEnumerator C.euclideanDual x y =
          (Nat.card C : ℚ)⁻¹ *
            ∑ u : C, ∏ i : Fin 2, (x i + (-1 : ℚ) ^ ((u : Fin 2 → ZMod 2) i).val * y i) ∧
        (Nat.card C.euclideanDual : ℚ) = 4 ∧
        (Nat.card C : ℚ) = 1) := by
  refine ⟨?_, ?_⟩
  · intro R _ x y
    refine ⟨?_, ?_, ?_⟩
    · simp [Fin.prod_univ_two]
    · simp [Fin.prod_univ_two]
    · simp [Fin.prod_univ_two]
      ring
  · intro x y
    classical
    let C := (⊥ : TauCeti.LinearCode (ZMod 2) (Fin 2))
    have hdual : (Nat.card C.euclideanDual : ℚ) = 4 := by
      have htop : Nat.card ↥(⊤ : TauCeti.LinearCode (ZMod 2) (Fin 2)) = 4 := by
        rw [Nat.card_congr (Submodule.topEquiv (R := ZMod 2) (M := Fin 2 → ZMod 2)).toEquiv,
          Nat.card_fun, Nat.card_zmod, Nat.card_fin]
        norm_num
      rw [show C.euclideanDual = ⊤ from Submodule.euclideanDual_bot_eq_top, htop]
      norm_num
    have hbot : (Nat.card C : ℚ) = 1 := by
      simp [C]
    exact ⟨perCoordWeightEnumerator_eq_inv_card_mul C x y,
      perCoordWeightEnumerator_euclideanDual_eq_inv_card_mul C x y, hdual, hbot⟩

end Witnesses

end InformationTheory
