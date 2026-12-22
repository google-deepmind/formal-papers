/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.NicholsAlgebra.ArithmeticRootSystem
public import PaperLib.RepresentationTheory.NicholsAlgebra.RankTwoClosure

import PaperLib.RepresentationTheory.NicholsAlgebra.FiniteChamberArithmetic
import PaperLib.RepresentationTheory.NicholsAlgebra.RankTwoSL2
import Mathlib.Tactic

/-!
# Heckenberger's Rank-2 Classification of Arithmetic Generalized Dynkin Diagrams

This module proves Heckenberger's rank-2 classification theorem unconditionally under standard Lean
axioms in characteristic zero: a connected generalized Dynkin diagram `D` on `Fin 2` over a
characteristic-zero field `K` is arithmetic (`D.IsArithmetic`) if and only if `D` belongs to
Heckenberger's Table 1 (`IsTable1RankTwoGDD D`).

## Proof outline

1. `exists_local_chamber_violation` (`RankTwoSL2`) yields a connected arithmetic chamber `D'`
   reached from `D` by a reflection word `w` and optional swap satisfying one of three tight
   local Cartan configurations: `(1, 1)`, `(1, 2)` with `m₁(s₀(D')) ≤ 5` or
   `m₀(s₁(D')) ≤ 3`, or `(1, 3)` with `m₀(s₁(D')) = 1 ∧ m₁(s₀(D')) ≤ 5`.
2. Algebraic case analysis on these three local configurations places `D'` in `IsTable1RankTwoGDD`.
3. Reflection closure (`isTable1RankTwoGDD_of_reflMatrixWord`, `RankTwoClosure`) pulls
   `IsTable1RankTwoGDD` back along `w` from `D'` to `D`, and `isArithmetic_of_isTable1RankTwoGDD`
   gives the converse.

## Main results

* `PaperLib.NicholsAlgebra.isArithmetic_fin2_iff_isTable1RankTwoGDD`

## References

* I. Heckenberger, *Rank 2 Nichols algebras with finite arithmetic root system*,
  Algebr. Represent. Theory **11** (2008), 115–132, Theorem 4 and Table 1.
* I. Heckenberger, *Classification of arithmetic root systems*,
  Adv. Math. **220** (2009), 59–124, Table 1.
* Zhengtang Tan, Shouchuan Zhang, *Classification of quasi-affine Generalized Dynkin Diagrams
  with Rank 3 and Rank 2*, arXiv:2406.12867 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix
open NicholsAlgebra NicholsAlgebra.GeneralizedDynkinDiagram

namespace PaperLib.NicholsAlgebra

/-! ### 1. Local `Fin 2`, reflection, and root-of-unity helpers -/

section Helpers

variable {K : Type*} [Field K]

private lemma fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma mkFin2_eq_self (D : GeneralizedDynkinDiagram (Fin 2) Kˣ) :
    D = mkFin2 (D.vertexLabel 0) (D.edgeLabel 0 1) (D.vertexLabel 1) := by
  refine GeneralizedDynkinDiagram.ext (funext fun i ↦ ?_) (funext₂ fun i j ↦ ?_)
  · rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp
  · rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
    · simp
    · simp
    · simp [D.edgeLabel_symm]
    · simp

private lemma isIso_of_mkFin2_eq {d₀ e d₁ d₀' e' d₁' : Kˣ}
    (h0 : d₀ = d₀') (he : e = e') (h1 : d₁ = d₁') :
    (mkFin2 d₀ e d₁).IsIso (mkFin2 d₀' e' d₁') := by
  subst h0; subst he; subst h1; exact IsIso.refl _

private lemma isIso_of_mkFin2_swap {d₀ e d₁ d₀' e' d₁' : Kˣ}
    (h0 : d₀ = d₁') (he : e = e') (h1 : d₁ = d₀') :
    (mkFin2 d₀ e d₁).IsIso (mkFin2 d₀' e' d₁') := by
  refine isIso_iff.mpr ⟨{
    equiv := Equiv.swap (0 : Fin 2) 1
    vertexLabel_eq := fun i ↦ by fin_cases i <;> simp [h0, h1]
    edgeLabel_eq := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [he] }⟩

private lemma isArithmetic_ofBraiding_reflMatrix {D : GeneralizedDynkinDiagram (Fin 2) Kˣ}
    (h : D.IsArithmetic) (i : Fin 2) :
    (ofBraiding (reflMatrix D.toUpperBraiding i)).IsArithmetic := by
  have hq : IsArithmeticBraiding D.toUpperBraiding := by
    rwa [← isArithmetic_ofBraiding_iff, ofBraiding_toUpperBraiding]
  exact (isArithmetic_ofBraiding_iff _).mpr (hq.reflMatrix i)

private lemma isTwistEquiv_valMatrix_local {q₁ q₂ : Matrix (Fin 2) (Fin 2) Kˣ}
    (h : IsTwistEquiv q₁ q₂) : IsTwistEquiv (valMatrix q₁) (valMatrix q₂) := by
  rw [isTwistEquiv_iff] at h ⊢
  refine ⟨fun i ↦ congrArg Units.val (h.1 i), fun i j ↦ ?_⟩
  rw [mutualBraiding_valMatrix, mutualBraiding_valMatrix, h.2 i j]

private lemma rootStringLen_eq_of_isTwistEquiv {q₁ q₂ : Matrix (Fin 2) (Fin 2) Kˣ}
    (h : IsTwistEquiv q₁ q₂) (i j : Fin 2) :
    rootStringLen (valMatrix q₁) i j = rootStringLen (valMatrix q₂) i j := by
  by_cases hij : i = j
  · subst hij; rw [rootStringLen_self, rootStringLen_self]
  · have hc := (isTwistEquiv_valMatrix_local h).braidedCartanInt_eq i j
    rw [braidedCartanInt_of_ne _ hij, braidedCartanInt_of_ne _ hij] at hc
    omega

private lemma rootStringLen_mkFin2_spec {d₀ e d₁ : Kˣ} {i j : Fin 2} (hij : i ≠ j)
    (harith : (mkFin2 d₀ e d₁).IsArithmetic) :
    let q := (mkFin2 d₀ e d₁).toUpperBraiding
    let d := (mkFin2 d₀ e d₁).vertexLabel i
    let m := rootStringLen (valMatrix q) i j
    d ≠ 1 ∧ (d ^ (m + 1) = 1 ∨ d ^ m * e = 1) ∧
      ∀ s < m, d ^ (s + 1) ≠ 1 ∧ d ^ s * e ≠ 1 := by
  intro q d m
  have hq : IsArithmeticBraiding q := by
    rwa [← isArithmetic_ofBraiding_iff, ofBraiding_toUpperBraiding]
  have hadm : IsAdmissibleAt (valMatrix q) i j := (isArithmeticBraiding_iff.mp hq).1 [] i j
  have hof : ofBraiding q = mkFin2 d₀ e d₁ := ofBraiding_toUpperBraiding _
  have hd_ne : d ≠ 1 := by
    have h := (isArithmeticBraiding_iff.mp hq).2.1 [] i
    rw [reflMatrixWord_nil] at h
    have hv := congrArg (fun E ↦ E.vertexLabel i) hof
    rw [ofBraiding_vertexLabel] at hv
    dsimp only [d]; rwa [← hv]
  have hqii : valMatrix q i i = (d : K) := by
    have hv := congrArg (fun E ↦ E.vertexLabel i) hof
    rw [ofBraiding_vertexLabel] at hv
    simpa [valMatrix_apply] using congrArg Units.val hv
  have hmu : mutualBraiding (valMatrix q) i j = (e : K) := by
    have he := congrArg (fun E ↦ E.edgeLabel i j) hof
    rw [ofBraiding_edgeLabel_of_ne _ hij] at he
    have he2 : (mkFin2 d₀ e d₁).edgeLabel i j = e := by fin_cases i <;> fin_cases j <;> simp_all
    rw [he2] at he
    simpa [mutualBraiding_valMatrix] using congrArg Units.val he
  have hneK : valMatrix q i i ≠ 1 := by rw [hqii]; intro h; exact hd_ne (Units.ext h)
  have hserre : ∀ s, serreFactor (valMatrix q) i j s = 0 ↔ d ^ (s + 1) = 1 ∨ d ^ s * e = 1 :=
    fun s ↦ by
      rw [serreFactor_eq_zero_iff_pow_or_mul hneK, hqii, hmu]
      simp only [← Units.val_pow_eq_pow_val, ← Units.val_mul, Units.val_eq_one]
  refine ⟨hd_ne, (hserre m).mp (serreFactor_rootStringLen_eq_zero hij hadm), fun s hs ↦ ?_⟩
  have hns : serreFactor (valMatrix q) i j s ≠ 0 := serreFactor_ne_zero_of_lt_rootStringLen hs
  rw [ne_eq, hserre s] at hns
  push Not at hns
  exact hns

private lemma rootStringLen_mkFin2_zero {d₀ e d₁ : Kˣ}
    (harith : (mkFin2 d₀ e d₁).IsArithmetic) :
    let m := rootStringLen (valMatrix (mkFin2 d₀ e d₁).toUpperBraiding) 0 1
    d₀ ≠ 1 ∧ (d₀ ^ (m + 1) = 1 ∨ d₀ ^ m * e = 1) ∧
      ∀ s < m, d₀ ^ (s + 1) ≠ 1 ∧ d₀ ^ s * e ≠ 1 := by
  simpa only [mkFin2_vertexLabel_zero] using
    rootStringLen_mkFin2_spec (by decide : (0 : Fin 2) ≠ 1) harith

private lemma rootStringLen_mkFin2_one {d₀ e d₁ : Kˣ}
    (harith : (mkFin2 d₀ e d₁).IsArithmetic) :
    let m := rootStringLen (valMatrix (mkFin2 d₀ e d₁).toUpperBraiding) 1 0
    d₁ ≠ 1 ∧ (d₁ ^ (m + 1) = 1 ∨ d₁ ^ m * e = 1) ∧
      ∀ s < m, d₁ ^ (s + 1) ≠ 1 ∧ d₁ ^ s * e ≠ 1 := by
  simpa only [mkFin2_vertexLabel_one] using
    rootStringLen_mkFin2_spec (by decide : (1 : Fin 2) ≠ 0) harith

private lemma inv_pow_eq_of_pow {q : Kˣ} {M a b : ℕ} (hpow : q ^ M = 1) (hab : a + b = M) :
    q⁻¹ ^ a = q ^ b := by
  rw [inv_pow]
  exact (eq_inv_of_mul_eq_one_left (by rw [← pow_add, add_comm, hab, hpow])).symm

private lemma neg_one_pow_odd {k : ℕ} (hk : Odd k) : (-1 : Kˣ) ^ k = -1 := by
  apply Units.ext; simp [hk.neg_one_pow]

private lemma neg_one_pow_even {k : ℕ} (hk : Even k) : (-1 : Kˣ) ^ k = 1 := by
  apply Units.ext; simp [hk.neg_one_pow]

private lemma neg_one_ne_one_units [CharZero K] : (-1 : Kˣ) ≠ 1 := by
  intro h
  have hK : (-1 : K) = 1 := congrArg Units.val h
  exact two_ne_zero (by linear_combination -hK : (2 : K) = 0)

private lemma units_sq_eq_one_iff (x : Kˣ) : x ^ 2 = 1 ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro h
    have hK : (x : K) ^ 2 = 1 := by
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h
    rcases sq_eq_one_iff.mp hK with h1 | h2
    · exact Or.inl (Units.ext h1)
    · exact Or.inr (Units.ext h2)
  · rintro (rfl | rfl) <;> simp

private lemma units_cube_eq_one_cases {b x : Kˣ} (hb : b ^ 3 = 1) (hb1 : b ≠ 1)
    (hx : x ^ 3 = 1) : x = 1 ∨ x = b ∨ x = b ^ 2 := by
  have hK : ((x : K) - 1) * ((x : K) - (b : K)) * ((x : K) - (b : K) ^ 2) = 0 := by
    have hbK : (b : K) ^ 3 = 1 := by
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hb
    have hxK : (x : K) ^ 3 = 1 := by
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hx
    have hsum : (b : K) ^ 2 + (b : K) + 1 = 0 := by
      have hfac : ((b : K) - 1) * ((b : K) ^ 2 + (b : K) + 1) = 0 := by linear_combination hbK
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr (fun h ↦ hb1 (Units.ext h)))
    linear_combination hxK - (x : K) ^ 2 * hsum + (x : K) * hsum + ((x : K) - 1) * hbK
  rcases mul_eq_zero.mp hK with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact Or.inl (Units.ext (sub_eq_zero.mp h1))
    · exact Or.inr (Or.inl (Units.ext (sub_eq_zero.mp h2)))
  · exact Or.inr (Or.inr (Units.ext (by
      simpa [Units.val_pow_eq_pow_val] using sub_eq_zero.mp h3)))

private lemma isPrimitiveRoot_of_prime_dvd {ζ : Kˣ} {M : ℕ} (hM : 1 ≤ M)
    (hpow : ζ ^ M = 1) (hprime : ∀ p : ℕ, p.Prime → p ∣ M → ζ ^ (M / p) ≠ 1) :
    IsPrimitiveRoot (ζ : K) M := by
  have hpowK : (ζ : K) ^ M = 1 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hpow
  rw [IsPrimitiveRoot.iff_orderOf]
  have hdvd : orderOf (ζ : K) ∣ M := orderOf_dvd_of_pow_eq_one hpowK
  have hpos : 0 < orderOf (ζ : K) := Nat.pos_of_dvd_of_pos hdvd (by omega)
  by_contra hne
  have hlt : orderOf (ζ : K) < M := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hne
  rcases hdvd with ⟨q, hq⟩
  have hqgt : 1 < q := by nlinarith
  obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd (by omega : q ≠ 1)
  have hpM : p ∣ M := dvd_trans hpq ⟨orderOf (ζ : K), by linarith⟩
  have hord_dvd : orderOf (ζ : K) ∣ M / p := by
    rcases hpq with ⟨r, rfl⟩
    refine ⟨r, ?_⟩
    have hmul : M = p * (orderOf (ζ : K) * r) := by linarith
    rw [hmul, Nat.mul_div_cancel_left _ hp.pos]
  have h1K : (ζ : K) ^ (M / p) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd
  exact hprime p hp hpM (Units.ext (by simpa [Units.val_pow_eq_pow_val] using h1K))

private lemma prim3_of_pow {ζ : Kˣ} (h3 : ζ ^ 3 = 1) (h1 : ζ ≠ 1) :
    IsPrimitiveRoot (ζ : K) 3 :=
  isPrimitiveRoot_of_prime_dvd (by decide) h3 fun p hp hpd ↦ by
    have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hpd
    subst hp3; simpa using h1

private lemma prim5_of_pow {ζ : Kˣ} (h5 : ζ ^ 5 = 1) (h1 : ζ ≠ 1) :
    IsPrimitiveRoot (ζ : K) 5 :=
  isPrimitiveRoot_of_prime_dvd (by decide) h5 fun p hp hpd ↦ by
    have hp5 : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hpd
    subst hp5; simpa using h1

private lemma prim7_of_pow {ζ : Kˣ} (h7 : ζ ^ 7 = 1) (h1 : ζ ≠ 1) :
    IsPrimitiveRoot (ζ : K) 7 :=
  isPrimitiveRoot_of_prime_dvd (by decide) h7 fun p hp hpd ↦ by
    have hp7 : p = 7 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hpd
    subst hp7; simpa using h1

private lemma prim8_of_pow4 [CharZero K] {ζ : Kˣ} (h4 : ζ ^ 4 = -1) :
    IsPrimitiveRoot (ζ : K) 8 :=
  isPrimitiveRoot_of_prime_dvd (by decide)
    (by rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul, h4]; simp) fun p hp hpd ↦ by
    have hp2 : p = 2 := by
      have hle := Nat.le_of_dvd (by decide) hpd
      have hge := hp.two_le
      interval_cases p <;> revert hp hpd <;> decide
    subst hp2; rw [show 8 / 2 = 4 by decide, h4]; exact neg_one_ne_one_units

private lemma prim9_of_pow {ζ : Kˣ} (h9 : ζ ^ 9 = 1) (h3 : ζ ^ 3 ≠ 1) :
    IsPrimitiveRoot (ζ : K) 9 :=
  isPrimitiveRoot_of_prime_dvd (by decide) h9 fun p hp hpd ↦ by
    have hp3 : p = 3 := by
      have hle := Nat.le_of_dvd (by decide) hpd
      have hge := hp.two_le
      interval_cases p <;> revert hp hpd <;> decide
    subst hp3; simpa using h3

private lemma prim12_of_pow6 [CharZero K] {ζ : Kˣ} (h6 : ζ ^ 6 = -1) (h4 : ζ ^ 4 ≠ 1) :
    IsPrimitiveRoot (ζ : K) 12 :=
  isPrimitiveRoot_of_prime_dvd (by decide)
    (by rw [show (12 : ℕ) = 6 * 2 by decide, pow_mul, h6]; simp) fun p hp hpd ↦ by
    have hp23 : p = 2 ∨ p = 3 := by
      have hle := Nat.le_of_dvd (by decide) hpd
      have hge := hp.two_le
      interval_cases p <;> revert hp hpd <;> decide
    rcases hp23 with rfl | rfl
    · rw [show 12 / 2 = 6 by decide, h6]; exact neg_one_ne_one_units
    · exact h4

private lemma prim15_of_pow {ζ : Kˣ} (h15 : ζ ^ 15 = 1)
    (h5 : ζ ^ 5 ≠ 1) (h3 : ζ ^ 3 ≠ 1) : IsPrimitiveRoot (ζ : K) 15 :=
  isPrimitiveRoot_of_prime_dvd (by decide) h15 fun p hp hpd ↦ by
    have hp35 : p = 3 ∨ p = 5 := by
      have hle := Nat.le_of_dvd (by decide) hpd
      have hge := hp.two_le
      interval_cases p <;> revert hp hpd <;> decide
    rcases hp35 with rfl | rfl
    · exact h5
    · exact h3

private lemma prim20_of_pow10 [CharZero K] {ζ : Kˣ} (h10 : ζ ^ 10 = -1) (h4 : ζ ^ 4 ≠ 1) :
    IsPrimitiveRoot (ζ : K) 20 :=
  isPrimitiveRoot_of_prime_dvd (by decide)
    (by rw [show (20 : ℕ) = 10 * 2 by decide, pow_mul, h10]; simp) fun p hp hpd ↦ by
    have hp25 : p = 2 ∨ p = 5 := by
      have hle := Nat.le_of_dvd (by decide) hpd
      have hge := hp.two_le
      interval_cases p <;> revert hp hpd <;> decide
    rcases hp25 with rfl | rfl
    · rw [show 20 / 2 = 10 by decide, h10]; exact neg_one_ne_one_units
    · exact h4

private lemma prim24_of_pow12 [CharZero K] {ζ : Kˣ} (h12 : ζ ^ 12 = -1) (h8 : ζ ^ 8 ≠ 1) :
    IsPrimitiveRoot (ζ : K) 24 :=
  isPrimitiveRoot_of_prime_dvd (by decide)
    (by rw [show (24 : ℕ) = 12 * 2 by decide, pow_mul, h12]; simp) fun p hp hpd ↦ by
    have hp23 : p = 2 ∨ p = 3 := by
      have hle := Nat.le_of_dvd (by decide) hpd
      have hge := hp.two_le
      interval_cases p <;> revert hp hpd <;> decide
    rcases hp23 with rfl | rfl
    · rw [show 24 / 2 = 12 by decide, h12]; exact neg_one_ne_one_units
    · exact h8

end Helpers

/-! ### 2. Local chamber algebra for the three tight configurations -/

section LocalChamberAlgebra

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private lemma table1_of_cartan_1_1 {d₀ e d₁ : Kˣ} (he : e ≠ 1)
    (harith : (mkFin2 d₀ e d₁).IsArithmetic)
    (hm0 : rootStringLen (valMatrix (mkFin2 d₀ e d₁).toUpperBraiding) 0 1 = 1)
    (hm1 : rootStringLen (valMatrix (mkFin2 d₀ e d₁).toUpperBraiding) 1 0 = 1) :
    IsTable1RankTwoGDD (mkFin2 d₀ e d₁) := by
  have hs0 := rootStringLen_mkFin2_zero harith
  have hs1 := rootStringLen_mkFin2_one harith
  have h0 := hs0.2.1
  have h1 := hs1.2.1
  have hd0 : d₀ ≠ 1 := hs0.1
  have hd1 : d₁ ≠ 1 := hs1.1
  simp only [hm0, hm1, pow_one] at h0 h1
  have h0' : d₀ = -1 ∨ d₀ = e⁻¹ := by
    rcases h0 with hsq | hmul
    · exact Or.inl ((units_sq_eq_one_iff d₀).mp hsq |>.resolve_left hd0)
    · exact Or.inr (eq_inv_of_mul_eq_one_left hmul)
  have h1' : d₁ = -1 ∨ d₁ = e⁻¹ := by
    rcases h1 with hsq | hmul
    · exact Or.inl ((units_sq_eq_one_iff d₁).mp hsq |>.resolve_left hd1)
    · exact Or.inr (eq_inv_of_mul_eq_one_left hmul)
  rw [isTable1RankTwoGDD_def]
  rcases h0' with rfl | rfl <;> rcases h1' with rfl | rfl
  · exact Or.inl ⟨e, he, Or.inr (Or.inr (IsIso.refl _))⟩
  · exact Or.inl ⟨e⁻¹, inv_ne_one.mpr he,
      Or.inr (Or.inl (isIso_of_mkFin2_eq rfl (by simp) rfl))⟩
  · exact Or.inl ⟨e⁻¹, inv_ne_one.mpr he,
      Or.inr (Or.inl (isIso_of_mkFin2_swap rfl (by simp) rfl))⟩
  · exact Or.inl ⟨e⁻¹, inv_ne_one.mpr he, Or.inl (isIso_of_mkFin2_eq rfl (by simp) rfl)⟩

private lemma table1_of_cartan_1_2 {d₀ e d₁ : Kˣ} (he : e ≠ 1)
    (harith : (mkFin2 d₀ e d₁).IsArithmetic)
    (hm0 : rootStringLen (valMatrix (mkFin2 d₀ e d₁).toUpperBraiding) 0 1 = 1)
    (hm1 : rootStringLen (valMatrix (mkFin2 d₀ e d₁).toUpperBraiding) 1 0 = 2)
    (hbound :
      rootStringLen (valMatrix (reflMatrix (mkFin2 d₀ e d₁).toUpperBraiding 0)) 1 0 ≤ 5 ∨
      rootStringLen (valMatrix (reflMatrix (mkFin2 d₀ e d₁).toUpperBraiding 1)) 0 1 ≤ 3) :
    IsTable1RankTwoGDD (mkFin2 d₀ e d₁) := by
  have hs0 := rootStringLen_mkFin2_zero harith
  have hs1 := rootStringLen_mkFin2_one harith
  have hd0 : d₀ ≠ 1 := hs0.1
  have hd1 : d₁ ≠ 1 := hs1.1
  have h0eq : d₀ = -1 ∨ d₀ = e⁻¹ := by
    have h := hs0.2.1; simp only [hm0, pow_one] at h
    rcases h with hsq | hmul
    · exact Or.inl ((units_sq_eq_one_iff d₀).mp hsq |>.resolve_left hd0)
    · exact Or.inr (eq_inv_of_mul_eq_one_left hmul)
  have h1eq : d₁ ^ 3 = 1 ∨ d₁ ^ 2 * e = 1 := by
    have h := hs1.2.1; simpa only [hm1] using h
  have hd1_sq : d₁ ^ 2 ≠ 1 := by simpa using (hs1.2.2 1 (by omega)).1
  have hd1_e : d₁ * e ≠ 1 := by simpa using (hs1.2.2 1 (by omega)).2
  by_cases hd1sqe : d₁ ^ 2 * e = 1
  · have he_eq : e = d₁⁻¹ ^ 2 := by rw [inv_pow]; exact eq_inv_of_mul_eq_one_right hd1sqe
    have hd1_sqK : (d₁ : K) ^ 2 ≠ 1 := fun h ↦
      hd1_sq (Units.ext (by simpa [Units.val_pow_eq_pow_val] using h))
    rw [isTable1RankTwoGDD_def]
    rcases h0eq with rfl | rfl
    · exact Or.inr (Or.inl ⟨d₁, hd1_sqK, Or.inr (Or.inr (Or.inl
        (isIso_of_mkFin2_eq rfl he_eq rfl)))⟩)
    · refine Or.inr (Or.inl ⟨d₁, hd1_sqK, Or.inl (isIso_of_mkFin2_eq ?_ he_eq rfl)⟩)
      rw [he_eq, inv_pow, inv_inv]
  · have hb3 : d₁ ^ 3 = 1 := h1eq.resolve_right hd1sqe
    have hb_prim : IsPrimitiveRoot (d₁ : K) 3 := prim3_of_pow hb3 hd1
    rcases h0eq with rfl | rfl
    · set b := d₁
      have hcart0 : braidedCartanInt (valMatrix (mkFin2 (-1) e b).toUpperBraiding) 0 1 = -1 := by
        rw [braidedCartanInt_of_ne _ (by decide), hm0]; rfl
      have hcart1 : braidedCartanInt (valMatrix (mkFin2 (-1) e b).toUpperBraiding) 1 0 = -2 := by
        rw [braidedCartanInt_of_ne _ (by decide), hm1]; rfl
      have hrefl0 : ofBraiding (reflMatrix (mkFin2 (-1) e b).toUpperBraiding 0) =
          mkFin2 (-1) e⁻¹ (-b * e) := by
        rw [ofBraiding_reflMatrix_mkFin2_zero (-1) e b 1 hcart0]
        congr 1 <;> simp
      have hrefl1 : ofBraiding (reflMatrix (mkFin2 (-1) e b).toUpperBraiding 1) =
          mkFin2 (-b * e ^ 2) (b ^ 2 * e⁻¹) b := by
        rw [ofBraiding_reflMatrix_mkFin2_one (-1) e b 2 hcart1]
        have hb4 : b ^ 4 = b := by
          rw [show (4 : ℕ) = 3 + 1 by decide, pow_add, hb3, one_mul, pow_one]
        congr 1
        · rw [show (2 * 2 : ℕ) = 4 by decide, hb4, neg_one_mul, neg_mul]
        · rw [show (2 * 2 : ℕ) = 4 by decide, inv_pow, hb4,
            show b⁻¹ = b ^ 2 by simpa using inv_pow_eq_of_pow hb3 (by decide : 1 + 2 = 3)]
      have harith0 : (mkFin2 (-1) e⁻¹ (-b * e)).IsArithmetic := by
        rw [← hrefl0]; exact isArithmetic_ofBraiding_reflMatrix harith 0
      have harith1 : (mkFin2 (-b * e ^ 2) (b ^ 2 * e⁻¹) b).IsArithmetic := by
        rw [← hrefl1]; exact isArithmetic_ofBraiding_reflMatrix harith 1
      have htw0 : IsTwistEquiv (reflMatrix (mkFin2 (-1) e b).toUpperBraiding 0)
          (mkFin2 (-1) e⁻¹ (-b * e)).toUpperBraiding :=
        ofBraiding_eq_iff_isTwistEquiv.mp (by rw [hrefl0, ofBraiding_toUpperBraiding])
      have htw1 : IsTwistEquiv (reflMatrix (mkFin2 (-1) e b).toUpperBraiding 1)
          (mkFin2 (-b * e ^ 2) (b ^ 2 * e⁻¹) b).toUpperBraiding :=
        ofBraiding_eq_iff_isTwistEquiv.mp (by rw [hrefl1, ofBraiding_toUpperBraiding])
      have hb1_ne : -b * e ≠ 1 := (rootStringLen_mkFin2_one harith0).1
      have hd0'_ne : -b * e ^ 2 ≠ 1 := (rootStringLen_mkFin2_zero harith1).1
      have hserre5 : ∃ k ≤ 5, (-b * e) ^ (k + 1) = 1 ∨ (-b * e) ^ k * e⁻¹ = 1 := by
        rcases hbound with hn5 | ha3
        · rw [rootStringLen_eq_of_isTwistEquiv htw0] at hn5
          exact ⟨_, hn5, (rootStringLen_mkFin2_one harith0).2.1⟩
        · rw [rootStringLen_eq_of_isTwistEquiv htw1] at ha3
          have hsp := (rootStringLen_mkFin2_zero harith1).2.1
          set a1 :=
            rootStringLen (valMatrix (mkFin2 (-b * e ^ 2) (b ^ 2 * e⁻¹) b).toUpperBraiding) 0 1
          interval_cases a1
          · rcases hsp with h1 | h2
            · exact absurd (by simpa using h1) hd0'_ne
            · exfalso; rw [pow_zero, one_mul] at h2
              have heq : e = b ^ 2 := (mul_inv_eq_one.mp h2).symm
              exact hd1_e (by rw [heq, ← pow_succ', hb3])
          · rcases hsp with h1 | h2
            · have hneg : -b * e ^ 2 = -1 :=
                (units_sq_eq_one_iff _).mp h1 |>.resolve_left hd0'_ne
              have hbe2 : b * e ^ 2 = 1 := by
                have := congrArg Neg.neg hneg; simpa [neg_mul] using this
              have he2 : e ^ 2 = b ^ 2 := by
                have := congrArg (· * b ^ 2) hbe2
                rw [mul_comm, ← mul_assoc, ← pow_succ, hb3, one_mul, one_mul] at this
                exact this
              have hsq : (e * b⁻¹) ^ 2 = 1 := by
                rw [mul_pow, he2, inv_pow, mul_inv_cancel]
              rcases (units_sq_eq_one_iff _).mp hsq with hpos | hneg'
              · exfalso; have he_eq : e = b := mul_inv_eq_one.mp hpos
                rw [he_eq, ← pow_succ, hb3] at hd1sqe; exact hd1sqe rfl
              · have he_eq : e = -b := by
                  have := congrArg (· * b) hneg'; simpa [mul_assoc] using this
                refine ⟨2, by decide, Or.inl ?_⟩
                rw [he_eq, mul_neg, neg_mul, neg_neg, ← sq, ← pow_mul,
                  show (2 * 3 : ℕ) = 3 * 2 by decide, pow_mul, hb3, one_pow]
            · rw [pow_one] at h2
              have he_m1 : e = -1 := by
                have h3 : -e = 1 := by
                  have : (-b * e ^ 2) * (b ^ 2 * e⁻¹) = -e := by
                    rw [neg_mul, neg_mul, mul_assoc, mul_left_comm (e ^ 2), ← mul_assoc b,
                      ← pow_succ', hb3, one_mul, sq, mul_assoc, mul_inv_cancel, mul_one]
                  rwa [this] at h2
                exact neg_eq_iff_eq_neg.mp h3
              refine ⟨2, by decide, Or.inl ?_⟩
              rw [he_m1, mul_neg, mul_one, neg_neg, hb3]
          · rcases hsp with h1 | h2
            · rcases units_cube_eq_one_cases hb3 hd1 h1 with h1' | h2' | h3'
              · exact absurd h1' hd0'_ne
              · have he2 : e ^ 2 = -1 := by
                  have := congrArg (b⁻¹ * ·) h2'
                  rw [neg_mul, mul_neg, ← mul_assoc, inv_mul_cancel, one_mul] at this
                  exact neg_eq_iff_eq_neg.mp this
                refine ⟨3, by decide, Or.inr ?_⟩
                rw [mul_pow, neg_pow, neg_one_pow_odd (by decide : Odd 3), hb3, mul_one,
                  show e ^ 3 = e ^ 2 * e by rw [pow_succ], he2, neg_one_mul, neg_mul, neg_one_mul,
                  neg_mul, neg_neg, mul_inv_cancel]
              · have he2 : e ^ 2 = -b := by
                  have := congrArg (b⁻¹ * ·) h3'
                  rw [neg_mul, mul_neg, ← mul_assoc, inv_mul_cancel, one_mul,
                    sq b, ← mul_assoc, inv_mul_cancel, one_mul] at this
                  exact neg_eq_iff_eq_neg.mp this
                refine ⟨3, by decide, Or.inl ?_⟩
                rw [mul_pow, neg_pow, neg_one_pow_even (by decide : Even 4), one_mul,
                  show b ^ 4 = b by
                    rw [show (4 : ℕ) = 3 + 1 by decide, pow_add, hb3, one_mul, pow_one],
                  show e ^ 4 = (e ^ 2) ^ 2 by rw [← pow_mul], he2, neg_sq, ← pow_succ', hb3]
            · have hbe3 : b * e ^ 3 = 1 := by
                have hcalc : (-b * e ^ 2) ^ 2 * (b ^ 2 * e⁻¹) = b * e ^ 3 := by
                  rw [neg_mul, neg_sq, mul_pow, ← pow_mul, mul_assoc,
                    mul_left_comm (e ^ 4), ← mul_assoc (b ^ 2), ← pow_add,
                    show (2 + 2 : ℕ) = 3 + 1 by decide, pow_add, hb3, one_mul, pow_one,
                    show e ^ 4 = e ^ 3 * e by rw [pow_succ], mul_assoc, mul_inv_cancel, mul_one]
                rwa [hcalc] at h2
              refine ⟨4, by decide, Or.inr ?_⟩
              rw [mul_pow, neg_pow, neg_one_pow_even (by decide : Even 4), one_mul,
                show b ^ 4 = b by
                  rw [show (4 : ℕ) = 3 + 1 by decide, pow_add, hb3, one_mul, pow_one],
                show e ^ 4 = e ^ 3 * e by rw [pow_succ], mul_assoc, mul_assoc, mul_inv_cancel,
                mul_one, hbe3]
          · rcases hsp with h1 | h2
            · have hsq4 : ((-b * e ^ 2) ^ 2) ^ 2 = 1 := by rwa [← pow_mul]
              rcases (units_sq_eq_one_iff _).mp hsq4 with hsq1 | hsqm1
              · rcases (units_sq_eq_one_iff _).mp hsq1 with h1' | hneg
                · exact absurd h1' hd0'_ne
                · have hbe2 : b * e ^ 2 = 1 := by
                    have := congrArg Neg.neg hneg; simpa [neg_mul] using this
                  have he2 : e ^ 2 = b ^ 2 := by
                    have := congrArg (· * b ^ 2) hbe2
                    rw [mul_comm, ← mul_assoc, ← pow_succ, hb3, one_mul, one_mul] at this
                    exact this
                  have hsq : (e * b⁻¹) ^ 2 = 1 := by
                    rw [mul_pow, he2, inv_pow, mul_inv_cancel]
                  rcases (units_sq_eq_one_iff _).mp hsq with hpos | hneg'
                  · exfalso; have he_eq : e = b := mul_inv_eq_one.mp hpos
                    rw [he_eq, ← pow_succ, hb3] at hd1sqe; exact hd1sqe rfl
                  · have he_eq : e = -b := by
                      have := congrArg (· * b) hneg'; simpa [mul_assoc] using this
                    refine ⟨2, by decide, Or.inl ?_⟩
                    rw [he_eq, mul_neg, neg_mul, neg_neg, ← sq, ← pow_mul,
                      show (2 * 3 : ℕ) = 3 * 2 by decide, pow_mul, hb3, one_pow]
              · have h5 : -b ^ 2 * e ^ 4 = 1 := by
                  rw [neg_mul, neg_sq, mul_pow, ← pow_mul] at hsqm1
                  have := congrArg Neg.neg hsqm1
                  simpa [neg_mul] using this
                refine ⟨5, by decide, Or.inr ?_⟩
                rw [mul_pow, neg_pow, neg_one_pow_odd (by decide : Odd 5),
                  show b ^ 5 = b ^ 2 by
                    rw [show (5 : ℕ) = 3 + 2 by decide, pow_add, hb3, one_mul],
                  show e ^ 5 = e ^ 4 * e by rw [pow_succ], neg_one_mul, mul_assoc, mul_assoc,
                  mul_inv_cancel, mul_one, h5]
            · have h5 : -b ^ 2 * e ^ 5 = 1 := by
                have hcalc : (-b * e ^ 2) ^ 3 * (b ^ 2 * e⁻¹) = -b ^ 2 * e ^ 5 := by
                  rw [mul_pow, neg_pow, neg_one_pow_odd (by decide : Odd 3), hb3, mul_one,
                    ← pow_mul, neg_one_mul, neg_mul, mul_left_comm (e ^ (2 * 3)),
                    show e ^ (2 * 3) = e ^ 5 * e by
                      rw [show (2 * 3 : ℕ) = 5 + 1 by decide, pow_succ],
                    mul_assoc, mul_inv_cancel, mul_one, ← neg_mul]
                rwa [hcalc] at h2
              refine ⟨4, by decide, Or.inl ?_⟩
              rw [mul_pow, neg_pow, neg_one_pow_odd (by decide : Odd 5),
                show b ^ 5 = b ^ 2 by
                  rw [show (5 : ℕ) = 3 + 2 by decide, pow_add, hb3, one_mul],
                neg_one_mul, h5]
      have h_e3_neg : e ^ 3 = -1 → IsTable1RankTwoGDD (mkFin2 (-1) e b) := fun he3 ↦ by
        have hne3 : (-e) ^ 3 = 1 := by
          rw [neg_pow, neg_one_pow_odd (by decide : Odd 3), he3]; simp
        rcases units_cube_eq_one_cases hb3 hd1 hne3 with h1 | h2 | h3
        · have he_eq : e = -1 := neg_eq_iff_eq_neg.mp h1
          have hm1_3 : ((-1 : Kˣ) : K) ^ 3 ≠ 1 := by
            have : ((-1 : Kˣ) : K) ^ 3 = -1 := by norm_num
            rw [this]; intro h; exact neg_one_ne_one_units (Units.ext h)
          rw [isTable1RankTwoGDD_def]
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, -1, hb_prim, neg_one_ne_one_units, hm1_3,
            isIso_of_mkFin2_swap rfl (by rw [he_eq]; simp) rfl⟩)))
        · have he_eq : e = -b := neg_eq_iff_eq_neg.mp h2
          rw [isTable1RankTwoGDD_def]
          exact Or.inr (Or.inr (Or.inl ⟨b, hb_prim, Or.inr (isIso_of_mkFin2_eq rfl he_eq rfl)⟩))
        · exfalso; apply hb1_ne
          have he_eq : e = -b ^ 2 := neg_eq_iff_eq_neg.mp h3
          rw [he_eq, mul_neg, neg_mul, neg_neg, ← pow_succ', hb3]
      rcases hserre5 with ⟨k, hk, hkz⟩
      interval_cases k
      · rcases hkz with h1 | h2
        · exact absurd (by simpa using h1) hb1_ne
        · exact absurd (by simpa using h2) (inv_ne_one.mpr he)
      · rcases hkz with h1 | h2
        · exfalso
          have hneg : -b * e = -1 := (units_sq_eq_one_iff _).mp h1 |>.resolve_left hb1_ne
          have hbe : b * e = 1 := by
            have := congrArg Neg.neg hneg; simpa [neg_mul] using this
          exact hd1_e hbe
        · exfalso
          rw [pow_one, mul_assoc, mul_inv_cancel, mul_one] at h2
          have h3 := congrArg (· ^ 3) h2
          rw [neg_pow, neg_one_pow_odd (by decide : Odd 3), hb3, mul_one, one_pow] at h3
          exact neg_one_ne_one_units h3
      · rcases hkz with h1 | h2
        · apply h_e3_neg
          rw [mul_pow, neg_pow, neg_one_pow_odd (by decide : Odd 3), hb3, mul_one,
            neg_one_mul] at h1
          exact neg_eq_iff_eq_neg.mp h1
        · exfalso
          rw [neg_mul, neg_sq, mul_pow, mul_assoc, sq e, mul_assoc, mul_inv_cancel, mul_one] at h2
          exact hd1sqe h2
      · rcases hkz with h1 | h2
        · have hbe4 : b * e ^ 4 = 1 := by
            rw [mul_pow, neg_pow, neg_one_pow_even (by decide : Even 4), one_mul,
              show b ^ 4 = b by
                rw [show (4 : ℕ) = 3 + 1 by decide, pow_add, hb3, one_mul, pow_one]] at h1
            exact h1
          have hsq : (e ^ 2 * b⁻¹) ^ 2 = 1 := by
            rw [mul_pow, ← pow_mul,
              show b⁻¹ ^ 2 = b by simpa using (inv_pow_eq_of_pow hb3 (by decide : 2 + 1 = 3))]
            rwa [mul_comm]
          rcases (units_sq_eq_one_iff _).mp hsq with hpos | hneg
          · exfalso
            have he2 : e ^ 2 = b := mul_inv_eq_one.mp hpos
            have hsq2 : (e * b) ^ 2 = 1 := by rw [mul_pow, he2, ← pow_succ', hb3]
            rcases (units_sq_eq_one_iff _).mp hsq2 with h1' | h2'
            · exact hd1_e (by rwa [mul_comm])
            · apply hb1_ne
              rw [neg_mul, mul_comm, h2', neg_neg]
          · have he2 : e ^ 2 = -b := by
              have := congrArg (· * b) hneg; simpa [mul_assoc] using this
            set q := e⁻¹
            have hq2 : q ^ 2 = -b ^ 2 := by
              rw [inv_pow, he2, inv_neg,
                show b⁻¹ = b ^ 2 by simpa using inv_pow_eq_of_pow hb3 (by decide : 1 + 2 = 3)]
            have hq6 : q ^ 6 = -1 := by
              rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, hq2, neg_pow,
                neg_one_pow_odd (by decide : Odd 3), ← pow_mul,
                show (2 * 3 : ℕ) = 3 * 2 by decide, pow_mul, hb3, one_pow, mul_one]
            have hq4 : q ^ 4 ≠ 1 := by
              rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hq2, neg_sq, ← pow_mul,
                show (2 * 2 : ℕ) = 3 + 1 by decide, pow_add, hb3, one_mul, pow_one]
              exact hd1
            rw [isTable1RankTwoGDD_def]
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨q, prim12_of_pow6 hq6 hq4, Or.inr (Or.inl (isIso_of_mkFin2_swap rfl ?_ ?_))⟩)))))
            · simp [q]
            · simp [q, he2]
        · have he2 : e ^ 2 = -1 := by
            rw [mul_pow, neg_pow, neg_one_pow_odd (by decide : Odd 3), hb3, mul_one,
              neg_one_mul, show e ^ 3 = e ^ 2 * e by rw [pow_succ], neg_mul, mul_assoc,
              mul_inv_cancel, mul_one] at h2
            exact neg_eq_iff_eq_neg.mp h2
          set q := -b ^ 2 * e
          have hq2 : q ^ 2 = -b := by
            dsimp only [q]
            rw [neg_mul, neg_sq, mul_pow, he2, ← pow_mul,
              show (2 * 2 : ℕ) = 3 + 1 by decide, pow_add, hb3, one_mul, pow_one,
              mul_neg, mul_one]
          have hq6 : q ^ 6 = -1 := by
            rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, hq2, neg_pow,
              neg_one_pow_odd (by decide : Odd 3), hb3, mul_one]
          have hq4 : q ^ 4 ≠ 1 := by
            rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hq2, neg_sq]
            exact hd1_sq
          have hq3 : q ^ 3 = e := by
            rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, pow_one, hq2,
              show (-b) * (-b ^ 2 * e) = b ^ 3 * e by
                rw [neg_mul, neg_mul, mul_neg, neg_neg, ← mul_assoc, ← pow_succ'],
              hb3, one_mul]
          rw [isTable1RankTwoGDD_def]
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨q, prim12_of_pow6 hq6 hq4, Or.inr (Or.inl (isIso_of_mkFin2_swap rfl ?_ ?_))⟩))))))
          · exact hq3.symm
          · rw [hq2, neg_neg]
      · rcases hkz with h1 | h2
        · have h5 : (-e) ^ 5 = b := by
            rw [mul_pow, neg_pow, neg_one_pow_odd (by decide : Odd 5),
              show b ^ 5 = b ^ 2 by rw [show (5 : ℕ) = 3 + 2 by decide, pow_add, hb3, one_mul],
              neg_one_mul] at h1
            have h1' : b ^ 2 * (-e) ^ 5 = 1 := by
              rw [neg_pow, neg_one_pow_odd (by decide : Odd 5), neg_one_mul, mul_neg, ← neg_mul]
              exact h1
            have := congrArg (b * ·) h1'
            rwa [← mul_assoc, ← pow_succ', hb3, one_mul, mul_one] at this
          have hne15 : (-e) ^ 15 = 1 := by
            rw [show (15 : ℕ) = 5 * 3 by decide, pow_mul, h5, hb3]
          have hne3 : (-e) ^ 3 ≠ 1 := fun h3 ↦ by
            have hne2 : (-e) ^ 2 = b := by
              rw [show (5 : ℕ) = 3 + 2 by decide, pow_add, h3, one_mul] at h5; exact h5
            have hne1 : -e = b ^ 2 := by
              have := congrArg ((-e) * ·) hne2
              rw [← pow_succ', h3] at this
              have h4 := congrArg (· * b ^ 2) this
              rw [one_mul, mul_assoc, ← pow_succ', hb3, mul_one] at h4
              exact h4.symm
            apply hb1_ne
            have he_eq : e = -b ^ 2 := neg_eq_iff_eq_neg.mp hne1
            rw [he_eq, mul_neg, neg_mul, neg_neg, ← pow_succ', hb3]
          set q := (-e) ^ 7
          have hq5 : q ^ 5 = b := by
            dsimp only [q]; rw [← pow_mul, show (7 * 5 : ℕ) = 15 * 2 + 5 by decide,
              pow_add, pow_mul, hne15, one_pow, one_mul, h5]
          have hq15 : q ^ 15 = 1 := by
            rw [show (15 : ℕ) = 5 * 3 by decide, pow_mul, hq5, hb3]
          have hq3 : q ^ 3 ≠ 1 := fun h3 ↦ by
            have : (-e) ^ 3 = 1 := by
              have h21 : (-e) ^ 21 = 1 := by simpa [q, ← pow_mul] using h3
              have h6 : (-e) ^ 6 = 1 := by
                rw [show (21 : ℕ) = 15 + 6 by decide, pow_add, hne15, one_mul] at h21; exact h21
              have h12 : (-e) ^ 12 = 1 := by
                rw [show (12 : ℕ) = 6 * 2 by decide, pow_mul, h6, one_pow]
              have hmul := congrArg (· * (-e) ^ 3) h12
              rw [← pow_add, hne15, one_mul] at hmul; exact hmul.symm
            exact hne3 this
          have hq_e : -q⁻¹ ^ 2 = e := by
            dsimp only [q]
            rw [inv_pow, ← pow_mul, show (7 * 2 : ℕ) = 14 by decide,
              inv_eq_iff_eq_inv.mpr (by
                apply eq_inv_of_mul_eq_one_left; rw [← pow_succ, hne15])]
            simp
          rw [isTable1RankTwoGDD_def]
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inl ⟨q, prim15_of_pow hq15 (by rw [hq5]; exact hd1) hq3,
              Or.inr (Or.inr (Or.inl (isIso_of_mkFin2_swap rfl hq_e.symm hq5.symm)))⟩))))))))))))
        · have hbe3 : b * e ^ 3 = 1 := by
            rw [mul_pow, neg_pow, neg_one_pow_even (by decide : Even 4), one_mul,
              show b ^ 4 = b by
                rw [show (4 : ℕ) = 3 + 1 by decide, pow_add, hb3, one_mul, pow_one],
              show e ^ 4 = e ^ 3 * e by rw [pow_succ], mul_assoc, mul_assoc, mul_inv_cancel,
              mul_one] at h2
            exact h2
          set q := e⁻¹
          have hq3 : q ^ 3 = b := by
            dsimp only [q]; rw [inv_pow]; exact (eq_inv_of_mul_eq_one_left hbe3).symm
          have hq9 : q ^ 9 = 1 := by rw [show (9 : ℕ) = 3 * 3 by decide, pow_mul, hq3, hb3]
          rw [isTable1RankTwoGDD_def]
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨q, prim9_of_pow hq9 (by rw [hq3]; exact hd1),
              Or.inr (Or.inl (isIso_of_mkFin2_swap rfl (by simp [q]) hq3.symm))⟩)))))))
      · rcases hkz with h1 | h2
        · have he6 : (e ^ 3) ^ 2 = 1 := by
            rw [← pow_mul]
            rw [mul_pow, neg_pow, neg_one_pow_even (by decide : Even 6), one_mul,
              show b ^ 6 = 1 by rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul, hb3, one_pow],
              one_mul] at h1
            exact h1
          rcases (units_sq_eq_one_iff _).mp he6 with he3_1 | he3_m1
          · exfalso
            rcases units_cube_eq_one_cases hb3 hd1 he3_1 with rfl | rfl | rfl
            · exact he rfl
            · rw [← pow_succ, hb3] at hd1sqe; exact hd1sqe rfl
            · rw [← pow_succ', hb3] at hd1_e; exact hd1_e rfl
          · exact h_e3_neg he3_m1
        · have he4 : e ^ 4 = -b := by
            rw [mul_pow, neg_pow, neg_one_pow_odd (by decide : Odd 5),
              show b ^ 5 = b ^ 2 by rw [show (5 : ℕ) = 3 + 2 by decide, pow_add, hb3, one_mul],
              show e ^ 5 = e ^ 4 * e by rw [pow_succ], neg_one_mul, mul_assoc, mul_assoc,
              mul_inv_cancel, mul_one, neg_mul] at h2
            have h2' : b ^ 2 * e ^ 4 = -1 := neg_eq_iff_eq_neg.mp h2
            have := congrArg (b * ·) h2'
            rwa [← mul_assoc, ← pow_succ', hb3, one_mul, mul_neg, mul_one] at this
          have he12 : e ^ 12 = -1 := by
            rw [show (12 : ℕ) = 4 * 3 by decide, pow_mul, he4, neg_pow,
              neg_one_pow_odd (by decide : Odd 3), hb3, mul_one]
          have he24 : e ^ 24 = 1 := by
            rw [show (24 : ℕ) = 12 * 2 by decide, pow_mul, he12]; simp
          set q := e ^ 5
          have hq12 : q ^ 12 = -1 := by
            dsimp only [q]; rw [← pow_mul, show (5 * 12 : ℕ) = 24 * 2 + 12 by decide,
              pow_add, pow_mul, he24, one_pow, one_mul, he12]
          have hq8 : q ^ 8 ≠ 1 := by
            dsimp only [q]; rw [← pow_mul, show (5 * 8 : ℕ) = 24 + 16 by decide,
              pow_add, he24, one_mul, show (16 : ℕ) = 4 * 4 by decide, pow_mul, he4,
              neg_pow, neg_one_pow_even (by decide : Even 4), one_mul,
              show b ^ 4 = b by
                rw [show (4 : ℕ) = 3 + 1 by decide, pow_add, hb3, one_mul, pow_one]]
            exact hd1
          have hq5 : q ^ 5 = e := by
            dsimp only [q]; rw [← pow_mul, show (5 * 5 : ℕ) = 24 + 1 by decide,
              pow_add, he24, one_mul, pow_one]
          have hq4 : -q⁻¹ ^ 4 = b := by
            dsimp only [q]
            rw [inv_pow, ← pow_mul, show (5 * 4 : ℕ) = 20 by decide, ← inv_pow,
              inv_pow_eq_of_pow he24 (by decide : 20 + 4 = 24), he4, neg_neg]
          rw [isTable1RankTwoGDD_def]
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨q, prim24_of_pow12 hq12 hq8,
              Or.inr (Or.inr (Or.inl (isIso_of_mkFin2_swap rfl hq5.symm hq4.symm)))⟩)))))))))
    · have hq3 : ((e⁻¹ : Kˣ) : K) ^ 3 ≠ 1 := fun h ↦ by
        have he3 : (e⁻¹) ^ 3 = 1 := Units.ext (by simpa [Units.val_pow_eq_pow_val] using h)
        rcases units_cube_eq_one_cases hb3 hd1 he3 with h1 | h2 | h3
        · exact he (inv_eq_one.mp h1)
        · exact hd1_e (by rw [← h2, inv_mul_cancel])
        · exact hd1sqe (by rw [← h3, inv_mul_cancel])
      rw [isTable1RankTwoGDD_def]
      refine Or.inr (Or.inr (Or.inr (Or.inl
        ⟨d₁, e⁻¹, hb_prim, inv_ne_one.mpr he, hq3,
          isIso_of_mkFin2_swap rfl (by simp) rfl⟩)))

private lemma table1_of_cartan_1_3_1 {d₀ e d₁ : Kˣ}
    (harith : (mkFin2 d₀ e d₁).IsArithmetic)
    (hm0 : rootStringLen (valMatrix (mkFin2 d₀ e d₁).toUpperBraiding) 0 1 = 1)
    (hm1 : rootStringLen (valMatrix (mkFin2 d₀ e d₁).toUpperBraiding) 1 0 = 3)
    (ha1 : rootStringLen (valMatrix (reflMatrix (mkFin2 d₀ e d₁).toUpperBraiding 1)) 0 1 = 1)
    (hn5 :
      rootStringLen (valMatrix (reflMatrix (mkFin2 d₀ e d₁).toUpperBraiding 0)) 1 0 ≤ 5) :
    IsTable1RankTwoGDD (mkFin2 d₀ e d₁) := by
  have hs0 := rootStringLen_mkFin2_zero harith
  have hs1 := rootStringLen_mkFin2_one harith
  have hd0 : d₀ ≠ 1 := hs0.1
  have hd1 : d₁ ≠ 1 := hs1.1
  have h0eq : d₀ = -1 ∨ d₀ = e⁻¹ := by
    have h := hs0.2.1; simp only [hm0, pow_one] at h
    rcases h with hsq | hmul
    · exact Or.inl ((units_sq_eq_one_iff d₀).mp hsq |>.resolve_left hd0)
    · exact Or.inr (eq_inv_of_mul_eq_one_left hmul)
  have h1eq : d₁ ^ 4 = 1 ∨ d₁ ^ 3 * e = 1 := by
    have h := hs1.2.1; simpa only [hm1] using h
  have hd1_sq : d₁ ^ 2 ≠ 1 := by simpa using (hs1.2.2 1 (by omega)).1
  have hd1_3 : d₁ ^ 3 ≠ 1 := by simpa using (hs1.2.2 2 (by omega)).1
  have hcart0 : braidedCartanInt (valMatrix (mkFin2 d₀ e d₁).toUpperBraiding) 0 1 = -1 := by
    rw [braidedCartanInt_of_ne _ (by decide), hm0]; rfl
  have hcart1 : braidedCartanInt (valMatrix (mkFin2 d₀ e d₁).toUpperBraiding) 1 0 = -3 := by
    rw [braidedCartanInt_of_ne _ (by decide), hm1]; rfl
  by_cases hd13e : d₁ ^ 3 * e = 1
  · have he_eq : e = d₁⁻¹ ^ 3 := by rw [inv_pow]; exact eq_inv_of_mul_eq_one_right hd13e
    have hd1_2K : (d₁ : K) ^ 2 ≠ 1 := fun h ↦
      hd1_sq (Units.ext (by simpa [Units.val_pow_eq_pow_val] using h))
    have hd1_3K : (d₁ : K) ^ 3 ≠ 1 := fun h ↦
      hd1_3 (Units.ext (by simpa [Units.val_pow_eq_pow_val] using h))
    rcases h0eq with rfl | rfl
    · set b := d₁
      have hrefl0 : ofBraiding (reflMatrix (mkFin2 (-1) e b).toUpperBraiding 0) =
          mkFin2 (-1) (b ^ 3) (-b⁻¹ ^ 2) := by
        rw [ofBraiding_reflMatrix_mkFin2_zero (-1) e b 1 hcart0]
        congr 1
        · rw [show (-1 : Kˣ)⁻¹ ^ 2 = 1 by simp, one_mul, he_eq, inv_pow, inv_inv]
        · rw [mul_one, pow_one, pow_one, mul_neg, mul_one, he_eq, inv_pow,
            show b ^ 3 = b * b ^ 2 by rw [pow_succ'], mul_inv, neg_mul, ← mul_assoc,
            mul_inv_cancel, one_mul, ← inv_pow]
      have harith0 : (mkFin2 (-1) (b ^ 3) (-b⁻¹ ^ 2)).IsArithmetic := by
        rw [← hrefl0]; exact isArithmetic_ofBraiding_reflMatrix harith 0
      have htw0 : IsTwistEquiv (reflMatrix (mkFin2 (-1) e b).toUpperBraiding 0)
          (mkFin2 (-1) (b ^ 3) (-b⁻¹ ^ 2)).toUpperBraiding :=
        ofBraiding_eq_iff_isTwistEquiv.mp (by rw [hrefl0, ofBraiding_toUpperBraiding])
      rw [rootStringLen_eq_of_isTwistEquiv htw0] at hn5
      have hs0' := rootStringLen_mkFin2_one harith0
      have hb1_ne : -b⁻¹ ^ 2 ≠ 1 := hs0'.1
      have hb2_ne_neg1 : b ^ 2 ≠ -1 := fun h ↦ hb1_ne (by
        rw [inv_pow, h, inv_neg, inv_one, neg_neg])
      have hb4_ne : b ^ 4 ≠ 1 := fun h ↦ by
        rcases (units_sq_eq_one_iff (b ^ 2)).mp (by rwa [← pow_mul]) with h1 | h2
        · exact hd1_sq h1
        · exact hb2_ne_neg1 h2
      have h_s0_2 :
          rootStringLen (valMatrix (mkFin2 (-1) (b ^ 3) (-b⁻¹ ^ 2)).toUpperBraiding) 1 0 = 2 →
          IsTable1RankTwoGDD (mkFin2 (-1) e b) := fun hm1' ↦ by
        set m0' :=
          rootStringLen (valMatrix (mkFin2 (-1) (b ^ 3) (-b⁻¹ ^ 2)).toUpperBraiding) 0 1
        have hm0' : m0' = 1 := by
          have hsp := (rootStringLen_mkFin2_zero harith0).2.2
          have hle : m0' ≤ 1 := by
            by_contra hgt; push Not at hgt
            exact (hsp 1 hgt).1 (by simp)
          have hge : 1 ≤ m0' := by
            by_contra hlt; push Not at hlt
            have h0 := (rootStringLen_mkFin2_zero harith0).2.1
            have hz : m0' = 0 := by omega
            change (-1 : Kˣ) ^ (m0' + 1) = 1 ∨ (-1 : Kˣ) ^ m0' * b ^ 3 = 1 at h0
            rw [hz] at h0
            rcases h0 with h1 | h2
            · simp at h1
            · exact hd1_3 (by simpa using h2)
          omega
        have hback :
            rootStringLen (valMatrix (reflMatrix (mkFin2 (-1) (b ^ 3) (-b⁻¹ ^ 2)).toUpperBraiding
              0)) 1 0 = 3 := by
          have htw_inv :
              IsTwistEquiv (reflMatrix (mkFin2 (-1) (b ^ 3) (-b⁻¹ ^ 2)).toUpperBraiding 0)
                (mkFin2 (-1) e b).toUpperBraiding := by
            have hadm : ∀ x : Fin 2,
                IsAdmissibleAt (valMatrix (mkFin2 (-1) e b).toUpperBraiding) 0 x := by
              have hq : IsArithmeticBraiding (mkFin2 (-1) e b).toUpperBraiding := by
                rwa [← isArithmetic_ofBraiding_iff, ofBraiding_toUpperBraiding]
              exact fun x ↦ (isArithmeticBraiding_iff.mp hq).1 [] 0 x
            have h1 := htw0.symm.reflMatrix 0
            rwa [reflMatrix_reflMatrix_of_adm _ 0 hadm] at h1
          rw [rootStringLen_eq_of_isTwistEquiv htw_inv, hm1]
        have htab0 : IsTable1RankTwoGDD (mkFin2 (-1) (b ^ 3) (-b⁻¹ ^ 2)) :=
          table1_of_cartan_1_2 hd1_3 harith0 hm0' hm1' (Or.inl (by omega))
        rw [← hrefl0] at htab0
        have hq : IsArithmeticBraiding (mkFin2 (-1) e b).toUpperBraiding := by
          rwa [← isArithmetic_ofBraiding_iff, ofBraiding_toUpperBraiding]
        have hback_tab := isTable1RankTwoGDD_of_reflMatrixWord hq [0]
          (by simpa [reflMatrixWord_cons, reflMatrixWord_nil] using htab0)
        rwa [ofBraiding_toUpperBraiding] at hback_tab
      set n :=
        rootStringLen (valMatrix (mkFin2 (-1) (b ^ 3) (-b⁻¹ ^ 2)).toUpperBraiding) 1 0
      have hnz : (-b⁻¹ ^ 2) ^ (n + 1) = 1 ∨ (-b⁻¹ ^ 2) ^ n * b ^ 3 = 1 := hs0'.2.1
      have hmin : ∀ s < n, (-b⁻¹ ^ 2) ^ (s + 1) ≠ 1 ∧ (-b⁻¹ ^ 2) ^ s * b ^ 3 ≠ 1 :=
        hs0'.2.2
      interval_cases n
      · rcases hnz with h1 | h2
        · exact absurd (by simpa using h1) hb1_ne
        · exact absurd (by simpa using h2) hd1_3
      · rcases hnz with h1 | h2
        · exfalso
          rw [show (1 + 1 : ℕ) = 2 by decide, neg_sq, ← pow_mul, inv_pow, inv_eq_one] at h1
          exact hb4_ne h1
        · exfalso
          rw [pow_one, inv_pow, neg_mul, show b ^ 3 = b ^ 2 * b by rw [pow_succ], ← mul_assoc,
            inv_mul_cancel, one_mul] at h2
          exact hd1_sq (by rw [sq]; have := neg_eq_iff_eq_neg.mp h2; rw [this]; simp)
      · exact h_s0_2 rfl
      · rcases hnz with h1 | h2
        · have hb8 : (b ^ 4) ^ 2 = 1 := by
            rw [← pow_mul]
            rw [show (3 + 1 : ℕ) = 4 by decide, neg_pow,
              neg_one_pow_even (by decide : Even 4), one_mul, ← pow_mul, inv_pow,
              inv_eq_one] at h1
            exact h1
          have hb4 : b ^ 4 = -1 := (units_sq_eq_one_iff _).mp hb8 |>.resolve_left hb4_ne
          have he_negb : e = -b := by
            rw [he_eq, inv_pow]; refine (eq_inv_of_mul_eq_one_left ?_).symm
            rw [neg_mul, ← pow_succ', hb4, neg_neg]
          rw [isTable1RankTwoGDD_def]
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨b, prim8_of_pow4 hb4,
              Or.inr (Or.inr (isIso_of_mkFin2_swap rfl he_negb rfl))⟩))))))))
        · have hb3_neg : b ^ 3 = -1 := by
            rw [neg_pow, neg_one_pow_odd (by decide : Odd 3), ← pow_mul, inv_pow,
              show b ^ 6 = b ^ 3 * b ^ 3 by rw [← pow_add], mul_inv, neg_one_mul, neg_mul,
              mul_assoc, inv_mul_cancel, mul_one] at h2
            simpa using congrArg Inv.inv (neg_eq_iff_eq_neg.mp h2)
          rw [isTable1RankTwoGDD_def]
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨b, hd1_2K, hd1_3K, isIso_of_mkFin2_swap hb3_neg.symm he_eq rfl⟩))))
      · rcases hnz with h1 | h2
        · have hb10 : b ^ 10 = -1 := by
            rw [show (4 + 1 : ℕ) = 5 by decide, neg_pow,
              neg_one_pow_odd (by decide : Odd 5), ← pow_mul, inv_pow, neg_one_mul] at h1
            simpa using congrArg Inv.inv (neg_eq_iff_eq_neg.mp h1)
          rw [isTable1RankTwoGDD_def]
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inl ⟨b, prim20_of_pow10 hb10 hb4_ne,
              Or.inl (isIso_of_mkFin2_swap rfl he_eq rfl)⟩)))))))))))
        · have hb5 : b ^ 5 = 1 := by
            rw [neg_pow, neg_one_pow_even (by decide : Even 4), one_mul, ← pow_mul, inv_pow,
              show b ^ 8 = b ^ 5 * b ^ 3 by rw [← pow_add], mul_inv, mul_assoc, inv_mul_cancel,
              mul_one, inv_eq_one] at h2
            exact h2
          have he_b2 : e = b ^ 2 := by
            rw [he_eq]; exact inv_pow_eq_of_pow hb5 (by decide : 3 + 2 = 5)
          rw [isTable1RankTwoGDD_def]
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨b, prim5_of_pow hb5 hd1,
              Or.inl (isIso_of_mkFin2_swap rfl he_b2 rfl)⟩))))))))))
      · rcases hnz with h1 | h2
        · have hb12 : (b ^ 6) ^ 2 = 1 := by
            rw [← pow_mul]
            rw [show (5 + 1 : ℕ) = 6 by decide, neg_pow,
              neg_one_pow_even (by decide : Even 6), one_mul, ← pow_mul, inv_pow,
              inv_eq_one] at h1
            exact h1
          rcases (units_sq_eq_one_iff _).mp hb12 with hb6_1 | hb6_m1
          · have hb3_neg : b ^ 3 = -1 :=
              (units_sq_eq_one_iff _).mp (by rwa [← pow_mul]) |>.resolve_left hd1_3
            rw [isTable1RankTwoGDD_def]
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨b, hd1_2K, hd1_3K, isIso_of_mkFin2_swap hb3_neg.symm he_eq rfl⟩))))
          · exfalso
            apply (hmin 2 (by omega)).1
            rw [show (2 + 1 : ℕ) = 3 by decide, neg_pow,
              neg_one_pow_odd (by decide : Odd 3), ← pow_mul, inv_pow, hb6_m1]
            simp
        · have hb7 : b ^ 7 = -1 := by
            rw [neg_pow, neg_one_pow_odd (by decide : Odd 5), ← pow_mul, inv_pow,
              show b ^ 10 = b ^ 7 * b ^ 3 by rw [← pow_add], mul_inv, neg_one_mul, neg_mul,
              mul_assoc, inv_mul_cancel, mul_one] at h2
            simpa using congrArg Inv.inv (neg_eq_iff_eq_neg.mp h2)
          set q := -b
          have hq7 : q ^ 7 = 1 := by
            dsimp only [q]; rw [neg_pow, neg_one_pow_odd (by decide : Odd 7), hb7]; simp
          have hq1 : q ≠ 1 := fun h ↦ hd1_sq (by
            have : b = -1 := neg_eq_iff_eq_neg.mp h; rw [this]; simp)
          have he_q : e = -q⁻¹ ^ 3 := by
            dsimp only [q]
            rw [he_eq, inv_neg, neg_pow, neg_one_pow_odd (by decide : Odd 3)]; simp
          rw [isTable1RankTwoGDD_def]
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr ⟨q, prim7_of_pow hq7 hq1,
              Or.inl (isIso_of_mkFin2_swap rfl he_q (by simp [q]))⟩))))))))))))
    · rw [isTable1RankTwoGDD_def]
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d₁, hd1_2K, hd1_3K,
        isIso_of_mkFin2_swap ?_ he_eq rfl⟩))))
      rw [he_eq, inv_pow, inv_inv]
  · have hd14 : d₁ ^ 4 = 1 := h1eq.resolve_right hd13e
    have hd12 : d₁ ^ 2 = -1 :=
      (units_sq_eq_one_iff (d₁ ^ 2)).mp (by rwa [← pow_mul]) |>.resolve_left hd1_sq
    have hrefl1 : ofBraiding (reflMatrix (mkFin2 d₀ e d₁).toUpperBraiding 1) =
        mkFin2 (d₀ * d₁ * e ^ 3) (-e⁻¹) d₁ := by
      rw [ofBraiding_reflMatrix_mkFin2_one d₀ e d₁ 3 hcart1]
      have h9 : d₁ ^ 9 = d₁ := by
        rw [show (9 : ℕ) = 4 * 2 + 1 by decide, pow_add, pow_mul, hd14, one_pow, one_mul, pow_one]
      have h6 : d₁⁻¹ ^ 6 = -1 := by
        rw [inv_pow, show (6 : ℕ) = 2 * 3 by decide, pow_mul, hd12,
          neg_one_pow_odd (by decide : Odd 3), inv_neg, inv_one]
      congr 1
      · rw [show (3 * 3 : ℕ) = 9 by decide, h9]
      · rw [show (2 * 3 : ℕ) = 6 by decide, h6, neg_one_mul]
    have harith1 : (mkFin2 (d₀ * d₁ * e ^ 3) (-e⁻¹) d₁).IsArithmetic := by
      rw [← hrefl1]; exact isArithmetic_ofBraiding_reflMatrix harith 1
    have htw1 : IsTwistEquiv (reflMatrix (mkFin2 d₀ e d₁).toUpperBraiding 1)
        (mkFin2 (d₀ * d₁ * e ^ 3) (-e⁻¹) d₁).toUpperBraiding :=
      ofBraiding_eq_iff_isTwistEquiv.mp (by rw [hrefl1, ofBraiding_toUpperBraiding])
    rw [rootStringLen_eq_of_isTwistEquiv htw1] at ha1
    have hs1' := rootStringLen_mkFin2_zero harith1
    have hd0'_ne : d₀ * d₁ * e ^ 3 ≠ 1 := hs1'.1
    have ha1z := hs1'.2.1
    simp only [ha1, pow_one] at ha1z
    have ha1_eq : d₀ * d₁ * e ^ 3 = -1 ∨ d₀ * d₁ * e ^ 3 * (-e⁻¹) = 1 := by
      rcases ha1z with hsq | hmul
      · exact Or.inl ((units_sq_eq_one_iff _).mp hsq |>.resolve_left hd0'_ne)
      · exact Or.inr hmul
    rcases h0eq with rfl | rfl
    · have hrefl0 : ofBraiding (reflMatrix (mkFin2 (-1) e d₁).toUpperBraiding 0) =
          mkFin2 (-1) e⁻¹ (-d₁ * e) := by
        rw [ofBraiding_reflMatrix_mkFin2_zero (-1) e d₁ 1 hcart0]
        congr 1 <;> simp
      have harith0 : (mkFin2 (-1) e⁻¹ (-d₁ * e)).IsArithmetic := by
        rw [← hrefl0]; exact isArithmetic_ofBraiding_reflMatrix harith 0
      have hb1_ne : -d₁ * e ≠ 1 := (rootStringLen_mkFin2_one harith0).1
      rcases ha1_eq with h1 | h2
      · have hde3 : d₁ * e ^ 3 = 1 := by
          have := congrArg Neg.neg h1; simpa [neg_mul] using this
        have hd1_eq : d₁ = -e ^ 3 := by
          have h1' := congrArg (d₁ * ·) hde3
          rw [← mul_assoc, ← sq, hd12, neg_one_mul, mul_one] at h1'
          exact h1'.symm
        have he6 : e ^ 6 = -1 := by
          have := congrArg (· ^ 2) hd1_eq
          rw [hd12, neg_sq, ← pow_mul] at this; exact this.symm
        have he4 : e ^ 4 ≠ 1 := fun h4 ↦ by
          have he2 : e ^ 2 = -1 := by
            rw [show (6 : ℕ) = 4 + 2 by decide, pow_add, h4, one_mul] at he6; exact he6
          have he_eq : e = d₁ := by
            rw [show e ^ 3 = e ^ 2 * e by rw [pow_succ], he2, neg_one_mul, neg_neg] at hd1_eq
            exact hd1_eq.symm
          apply hb1_ne; rw [he_eq, neg_mul, ← sq, hd12, neg_neg]
        rw [isTable1RankTwoGDD_def]
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨e, prim12_of_pow6 he6 he4,
            Or.inr (Or.inr (Or.inr (Or.inl (isIso_of_mkFin2_swap rfl rfl hd1_eq))))⟩)))))
      · have hde2 : d₁ * e ^ 2 = 1 := by
          rw [neg_one_mul, mul_neg, neg_mul, neg_mul, neg_neg,
            show e ^ 3 = e ^ 2 * e by rw [pow_succ],
            mul_assoc, mul_assoc, mul_inv_cancel, mul_one] at h2
          exact h2
        set q := -e⁻¹
        have hq2 : q ^ 2 = d₁ := by
          dsimp only [q]; rw [neg_sq, inv_pow]
          exact (eq_inv_of_mul_eq_one_left hde2).symm
        have hq4 : q ^ 4 = -1 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hq2, hd12]
        rw [isTable1RankTwoGDD_def]
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨q, prim8_of_pow4 hq4,
            Or.inr (Or.inl (isIso_of_mkFin2_swap rfl (by simp [q]) hq2.symm))⟩))))))))
    · rcases ha1_eq with h1 | h2
      · have he2 : e ^ 2 = d₁ := by
          have hde2 : d₁ * e ^ 2 = -1 := by
            rw [mul_comm e⁻¹ d₁, mul_assoc, show e ^ 3 = e * e ^ 2 by rw [pow_succ'],
              ← mul_assoc e⁻¹, inv_mul_cancel, one_mul] at h1
            exact h1
          have := congrArg (d₁ * ·) hde2
          rw [← mul_assoc, ← sq, hd12, neg_one_mul, mul_neg, mul_one] at this
          exact neg_inj.mp this
        have he4 : e ^ 4 = -1 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, he2, hd12]
        rw [isTable1RankTwoGDD_def]
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨e, prim8_of_pow4 he4, Or.inl (isIso_of_mkFin2_swap rfl rfl he2.symm)⟩))))))))
      · exfalso; apply hd13e
        have hde : -d₁ * e = 1 := by
          rw [mul_neg, mul_comm e⁻¹ d₁, mul_assoc d₁,
            show e ^ 3 = e * (e * e) by rw [pow_succ', sq],
            ← mul_assoc e⁻¹, inv_mul_cancel, one_mul, mul_assoc d₁, mul_assoc e,
            mul_inv_cancel, mul_one, ← neg_mul] at h2
          exact h2
        rw [show d₁ ^ 3 = d₁ ^ 2 * d₁ by rw [pow_succ], hd12, neg_one_mul, hde]

end LocalChamberAlgebra

/-! ### 3. Main rank-2 classification theorem -/

/-- **Heckenberger's rank-2 classification theorem** (unconditional under standard Lean axioms):
over a field `K` of characteristic zero, a connected generalized Dynkin diagram `D` on `Fin 2` is
arithmetic if and only if `D` satisfies `IsTable1RankTwoGDD`. -/
theorem isArithmetic_fin2_iff_isTable1RankTwoGDD
    {K : Type*} [Field K] [CharZero K] (D : GeneralizedDynkinDiagram (Fin 2) Kˣ)
    (hconn : D.IsConnected) :
    D.IsArithmetic ↔ IsTable1RankTwoGDD D := by
  constructor
  · intro harith
    obtain ⟨w, D', hiso, hconn', harith', hlocal⟩ :=
      exists_local_chamber_violation D hconn harith
    have he' : D'.edgeLabel 0 1 ≠ 1 := (isConnected_fin2_iff D').mp hconn'
    have hD'eq : D' = mkFin2 (D'.vertexLabel 0) (D'.edgeLabel 0 1) (D'.vertexLabel 1) :=
      mkFin2_eq_self D'
    have htab' : IsTable1RankTwoGDD D' := by
      rw [hD'eq] at harith' hlocal ⊢
      rcases hlocal with ⟨hm0, hm1⟩ | ⟨hm0, hm1, hb⟩ | ⟨hm0, hm1, ha1, hn5⟩
      · exact table1_of_cartan_1_1 he' harith' hm0 hm1
      · exact table1_of_cartan_1_2 he' harith' hm0 hm1 hb
      · exact table1_of_cartan_1_3_1 harith' hm0 hm1 ha1 hn5
    have htab_w : IsTable1RankTwoGDD (ofBraiding (reflMatrixWord D.toUpperBraiding w)) :=
      isTable1RankTwoGDD_of_isIso hiso.symm htab'
    have hq : IsArithmeticBraiding D.toUpperBraiding := by
      rwa [← isArithmetic_ofBraiding_iff, ofBraiding_toUpperBraiding]
    have htab := isTable1RankTwoGDD_of_reflMatrixWord hq w htab_w
    rwa [ofBraiding_toUpperBraiding] at htab
  · exact isArithmetic_of_isTable1RankTwoGDD

/-- Equivalence between rank-2 Classical Type 7 diagrams (`simpleChainGDD 2 q⁻¹ S`, `q ≠ 1`)
and the three explicit Type 7 normal forms in `IsTable1RankTwoGDD`. -/
theorem exists_simpleChainGDD_two_iff {K : Type*} [Field K]
    (D : GeneralizedDynkinDiagram (Fin 2) Kˣ) :
    (∃ (q : Kˣ) (S : Finset (Fin 2)), q ≠ 1 ∧ D.IsIso (simpleChainGDD 2 q⁻¹ S)) ↔
      (∃ q : Kˣ, q ≠ 1 ∧ (D.IsIso (mkFin2 q q⁻¹ q) ∨
        D.IsIso (mkFin2 (-1) q⁻¹ q) ∨ D.IsIso (mkFin2 (-1) q (-1)))) := by
  have hinv_eq_neg : ∀ {r : Kˣ}, r ≠ 1 → r = r⁻¹ → r = -1 := fun {r} hr h ↦
    (units_sq_eq_one_iff r).mp (by rw [sq, ← mul_inv_cancel r, ← h]) |>.resolve_left hr
  have hsc : ∀ (r : Kˣ) (hr : r ≠ 1) (S : Finset (Fin 2)),
      simpleChainGDD 2 r S =
        if (0 : Fin 2) ∈ S then
          (if (1 : Fin 2) ∈ S then mkFin2 r⁻¹ r (-1) else mkFin2 (-1) r⁻¹ r)
        else
          (if (1 : Fin 2) ∈ S then mkFin2 (-1) r (-1) else mkFin2 r r⁻¹ r) := by
    intro r hr S
    have h0v := simpleChainGDD_vertexLabel_of_lt r S (by decide : (0 : Fin 2).val + 1 < 2)
    have hev := simpleChainGDD_edgeLabel_succ r S (i := 0) (j := 1) rfl
    have h1v := simpleChainGDD_vertexLabel_of_not_lt r S (by decide : ¬ (1 : Fin 2).val + 1 < 2)
    have hnext : (⟨(0 : Fin 2).val + 1, by decide⟩ : Fin 2) = 1 := rfl
    rw [hnext] at h0v
    dsimp only at h0v
    rw [mkFin2_eq_self (simpleChainGDD 2 r S), h0v, hev, h1v]
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · simp [h0, h1]
    · by_cases heq : r = r⁻¹
      · have hneg := hinv_eq_neg hr heq; subst hneg; simp [h0, h1]
      · simp [h0, h1, heq]
    · by_cases heq : r⁻¹ = r
      · have hneg := hinv_eq_neg hr heq.symm; subst hneg; simp [h0, h1]
      · simp [h0, h1, heq]
    · simp [h0, h1]
  constructor
  · rintro ⟨q, S, hq, hiso⟩
    have hr : q⁻¹ ≠ 1 := inv_ne_one.mpr hq
    rw [hsc q⁻¹ hr S] at hiso
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S <;>
      simp only [h0, h1, ↓reduceIte] at hiso
    · exact ⟨q⁻¹⁻¹, inv_ne_one.mpr hr,
        Or.inr (Or.inl (hiso.trans (isIso_of_mkFin2_swap rfl (by simp) rfl)))⟩
    · exact ⟨q⁻¹, hr, Or.inr (Or.inl hiso)⟩
    · exact ⟨q⁻¹, hr, Or.inr (Or.inr hiso)⟩
    · exact ⟨q⁻¹, hr, Or.inl hiso⟩
  · rintro ⟨r, hr, h | h | h⟩
    · refine ⟨r⁻¹, ∅, inv_ne_one.mpr hr, ?_⟩
      rw [inv_inv, hsc r hr ∅]; simpa using h
    · refine ⟨r⁻¹, {0}, inv_ne_one.mpr hr, ?_⟩
      rw [inv_inv, hsc r hr {0}]
      have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
      have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
      simpa [h0, h1] using h
    · refine ⟨r⁻¹, {1}, inv_ne_one.mpr hr, ?_⟩
      rw [inv_inv, hsc r hr {1}]
      have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
      have h1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
      simpa [h0, h1] using h

end PaperLib.NicholsAlgebra
