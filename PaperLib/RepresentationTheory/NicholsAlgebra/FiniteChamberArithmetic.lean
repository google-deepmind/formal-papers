module

public import PaperLib.RepresentationTheory.NicholsAlgebra.ArithmeticRootSystem

import Mathlib.Tactic

/-!
# Finite-Chamber Arithmetic Root Systems

This module provides a generic finite-chamber arithmeticity criterion for generalized Dynkin
diagrams and a fast `ℕ`-based symbolic verification layer (`SignedLabel` and `SignedChamberSpec`)
for finite-order diagonal braidings whose chamber entries lie in `⟨-1, ζ⟩` for a primitive
`M`-th root of unity `ζ`.

## Main definitions

* `PaperLib.NicholsAlgebra.SignedLabel`: `ℕ`-backed symbolic representation `⟨neg, exp⟩` of
  `(±1) * ζ ^ exp`, equipped with computable modulo-`M` arithmetic (`one`, `norm`, `isOne`, `mul`,
  `inv`, `npow`, `zpow`, `eqb`, `serreZeroB`) and evaluation `SignedLabel.eval`.
* `PaperLib.NicholsAlgebra.singleRoot`: simple coordinate root vector in `List ℤ`.
* `PaperLib.NicholsAlgebra.SignedChamberSpec`: `List`-backed specification of a finite chamber
  system (`diagTbl`, `edgeTbl`, `cartanTbl`, `transTbl`, `rootsTbl`) with computable reflection
  steps (`reflDiagStep`, `reflEdgeStep`, `reflListVec`), Boolean verifier
  `SignedChamberSpec.check`, and diagram realization `SignedChamberSpec.toGDD`.

## Main results

* `PaperLib.NicholsAlgebra.SignedLabel.eval_eq_one_iff_isOne`,
  `PaperLib.NicholsAlgebra.SignedLabel.eval_eq_iff_eqb`,
  `PaperLib.NicholsAlgebra.SignedLabel.serreZeroB_iff`: exact correctness of symbolic `SignedLabel`
  arithmetic at any primitive `M`-th root of unity in characteristic zero (`1 ≤ M`).
* `PaperLib.NicholsAlgebra.isAdmissibleAt_and_braidedCartanInt_of_serreFactor`,
  `PaperLib.NicholsAlgebra.serreFactor_eq_zero_iff_pow_or_mul`,
  `PaperLib.NicholsAlgebra.ofBraiding_reflectBraiding_vertexLabel`,
  `PaperLib.NicholsAlgebra.ofBraiding_reflectBraiding_edgeLabel_of_ne`: diagram-level reflection
  formulas and Serre-factor admissibility criteria.
* `PaperLib.NicholsAlgebra.isArithmetic_of_finite_chamber`: generic arithmeticity criterion under
  standard Lean axioms for any finite closed chamber system with admissible chambers, non-`1`
  vertex labels, and closed finite root-vector sets.
* `PaperLib.NicholsAlgebra.isArithmetic_of_signedChamberSpec`: kernel-computable arithmeticity
  bridge turning `spec.check n C M = true` into `(spec.toGDD n C ζ t).IsArithmetic`.

## Implementation notes

To keep `by decide` fast in the Lean kernel, `SignedLabel` uses `Bool` and `ℕ` (never `Fin M` or
`ℤ` modular quotients inside inner loops), and `SignedChamberSpec.check` relies strictly on
`List`, `Bool`, `ℕ`, and `ℤ` operations before lifting to `Fin C`, `Fin n`, `Finset`, and
`Finsupp` inside `isArithmetic_of_signedChamberSpec`. All proofs use standard Lean axioms alone.

## References

* I. Heckenberger, *The Weyl groupoid of a Nichols algebra of diagonal type*,
  Invent. Math. **164** (2006), 175–188.
* I. Heckenberger, *Classification of arithmetic root systems*,
  Adv. Math. **220** (2009), 59–124.
* Zhengtang Tan, Shouchuan Zhang, *Classification of quasi-affine Generalized Dynkin Diagrams
  with Rank 3 and Rank 2*, arXiv:2406.12867 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.NicholsAlgebra

open _root_.NicholsAlgebra _root_.NicholsAlgebra.GeneralizedDynkinDiagram

/-! ### 1. Symbolic labels in `⟨-1, ζ⟩` and primitive-root correctness -/

/-- Symbolic signed power `⟨neg, exp⟩` representing `(if neg then -1 else 1) * ζ ^ exp` at a
primitive `M`-th root of unity `ζ`, designed for fast kernel `decide` evaluation. -/
@[ext]
structure SignedLabel where
  /-- Sign bit: `false` for `+1`, `true` for `-1`. -/
  neg : Bool
  /-- Nonnegative exponent of `ζ`. -/
  exp : ℕ
  deriving DecidableEq, Repr

namespace SignedLabel

/-- Evaluation of a symbolic label `x : SignedLabel` at `ζ : Kˣ`. -/
@[expose]
def eval {K : Type*} [CommRing K] (ζ : Kˣ) (x : SignedLabel) : Kˣ :=
  (if x.neg then -1 else 1) * ζ ^ x.exp

/-- Multiplicative identity label `⟨false, 0⟩`. -/
@[expose]
def one : SignedLabel := ⟨false, 0⟩

/-- Normalization reducing `x.exp` modulo `M` when `0 < M`. -/
@[expose]
def norm (M : ℕ) (x : SignedLabel) : SignedLabel :=
  if M == 0 then x else ⟨x.neg, x.exp % M⟩

/-- Computable Boolean test deciding whether `x.eval ζ = 1` at a primitive `M`-th root of unity
`ζ` in characteristic zero (`1 ≤ M`). -/
@[expose]
def isOne (M : ℕ) (x : SignedLabel) : Bool :=
  if M == 0 then false
  else
    let r := x.exp % M
    if !x.neg then r == 0 else (M % 2 == 0) && (r == M / 2)

/-- Product of two symbolic labels normalized modulo `M`. -/
@[expose]
def mul (M : ℕ) (a b : SignedLabel) : SignedLabel :=
  norm M ⟨a.neg != b.neg, a.exp + b.exp⟩

/-- Multiplicative inverse of a symbolic label modulo `M`. -/
@[expose]
def inv (M : ℕ) (a : SignedLabel) : SignedLabel :=
  ⟨a.neg, (M - a.exp % M) % M⟩

/-- Natural-number power `a ^ m` of a symbolic label normalized modulo `M`. -/
@[expose]
def npow (M : ℕ) (a : SignedLabel) (m : ℕ) : SignedLabel :=
  norm M ⟨a.neg && (m % 2 == 1),
    if M == 0 then a.exp * m else (a.exp % M) * (m % M)⟩

/-- Integer power `a ^ k` of a symbolic label normalized modulo `M`. -/
@[expose]
def zpow (M : ℕ) (a : SignedLabel) : ℤ → SignedLabel
  | Int.ofNat m => a.npow M m
  | Int.negSucc m => (a.npow M (m + 1)).inv M

/-- Computable Boolean equality test `a * b⁻¹ = 1` modulo `M`. -/
@[expose]
def eqb (M : ℕ) (a b : SignedLabel) : Bool :=
  (mul M a (inv M b)).isOne M

/-- Computable Boolean test checking whether the quantum Serre factor vanishes at step `m` for
diagonal label `u` and mutual braiding `mu`. -/
@[expose]
def serreZeroB (M : ℕ) (u mu : SignedLabel) (m : ℕ) : Bool :=
  (u.npow M (m + 1)).isOne M || (mul M (u.npow M m) mu).isOne M

/-- `SignedLabel.one` evaluates to `1`. -/
@[simp]
theorem eval_one {K : Type*} [CommRing K] (ζ : Kˣ) : one.eval ζ = 1 := by
  simp [one, eval]

private lemma pow_mod_of_pow_eq_one {K : Type*} [CommRing K] {ζ : Kˣ} {M : ℕ}
    (hpow : ζ ^ M = 1) (k : ℕ) : ζ ^ (k % M) = ζ ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k M]
  rw [pow_add, pow_mul, hpow, one_pow, one_mul]

/-- `norm M x` preserves evaluation at any `ζ` satisfying `ζ ^ M = 1`. -/
theorem eval_norm_of_pow_eq_one {K : Type*} [CommRing K] {ζ : Kˣ} {M : ℕ}
    (hpow : ζ ^ M = 1) (x : SignedLabel) : (x.norm M).eval ζ = x.eval ζ := by
  unfold norm
  split_ifs with h0
  · rfl
  · simp [eval, pow_mod_of_pow_eq_one hpow]

/-- `mul M a b` evaluates to `a.eval ζ * b.eval ζ` whenever `ζ ^ M = 1`. -/
theorem eval_mul_of_pow_eq_one {K : Type*} [CommRing K] {ζ : Kˣ} {M : ℕ}
    (hpow : ζ ^ M = 1) (a b : SignedLabel) :
    (mul M a b).eval ζ = a.eval ζ * b.eval ζ := by
  rw [mul, eval_norm_of_pow_eq_one hpow]
  unfold eval
  cases a.neg <;> cases b.neg <;> simp [pow_add, mul_left_comm]

/-- `inv M a` evaluates to `(a.eval ζ)⁻¹` whenever `1 ≤ M` and `ζ ^ M = 1`. -/
theorem eval_inv_of_pow_eq_one {K : Type*} [CommRing K] {ζ : Kˣ} {M : ℕ}
    (hM : 1 ≤ M) (hpow : ζ ^ M = 1) (a : SignedLabel) :
    (a.inv M).eval ζ = (a.eval ζ)⁻¹ := by
  unfold inv eval
  rw [mul_inv]
  have hsign : (if a.neg then (-1 : Kˣ) else 1) = (if a.neg then (-1 : Kˣ) else 1)⁻¹ := by
    cases a.neg <;> simp
  have hzeta : ζ ^ ((M - a.exp % M) % M) = (ζ ^ a.exp)⁻¹ := by
    rw [pow_mod_of_pow_eq_one hpow, ← pow_mod_of_pow_eq_one hpow a.exp]
    have hlt : a.exp % M < M := Nat.mod_lt _ (by omega)
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hlt), hpow]
  rw [← hsign, ← hzeta]

/-- `npow M a m` evaluates to `(a.eval ζ) ^ m` whenever `ζ ^ M = 1`. -/
theorem eval_npow_of_pow_eq_one {K : Type*} [CommRing K] {ζ : Kˣ} {M : ℕ}
    (hpow : ζ ^ M = 1) (a : SignedLabel) (m : ℕ) :
    (a.npow M m).eval ζ = a.eval ζ ^ m := by
  rw [npow, eval_norm_of_pow_eq_one hpow]
  unfold eval
  rw [mul_pow]
  have hsign : (if a.neg && (m % 2 == 1) then (-1 : Kˣ) else 1) =
      (if a.neg then (-1 : Kˣ) else 1) ^ m := by
    cases a.neg
    · simp
    · simp only [Bool.true_and, ↓reduceIte]
      have hdiv : m = 2 * (m / 2) + m % 2 := (Nat.div_add_mod m 2).symm
      conv_rhs => rw [hdiv]
      have hsq : (-1 : Kˣ) ^ 2 = 1 := Units.ext (by simp)
      rw [pow_add, pow_mul, hsq, one_pow, one_mul]
      rcases Nat.mod_two_eq_zero_or_one m with hmod | hmod <;> simp [hmod]
  have hzeta : ζ ^ (if M == 0 then a.exp * m else (a.exp % M) * (m % M)) = (ζ ^ a.exp) ^ m := by
    split_ifs with h0
    · rw [pow_mul]
    · rw [pow_mul, pow_mod_of_pow_eq_one hpow]
      have hpow_a : (ζ ^ a.exp) ^ M = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hpow, one_pow]
      exact pow_mod_of_pow_eq_one hpow_a m
  rw [hsign, hzeta]

/-- `zpow M a k` evaluates to `(a.eval ζ) ^ k` whenever `1 ≤ M` and `ζ ^ M = 1`. -/
theorem eval_zpow_of_pow_eq_one {K : Type*} [CommRing K] {ζ : Kˣ} {M : ℕ}
    (hM : 1 ≤ M) (hpow : ζ ^ M = 1) (a : SignedLabel) (k : ℤ) :
    (a.zpow M k).eval ζ = a.eval ζ ^ k := by
  cases k with
  | ofNat m => simp [zpow, eval_npow_of_pow_eq_one hpow]
  | negSucc m =>
    rw [zpow, zpow_negSucc, eval_inv_of_pow_eq_one hM hpow, eval_npow_of_pow_eq_one hpow]

/-- Exact characterization of `x.eval ζ = 1` via `x.isOne M` when `ζ` is a primitive `M`-th root
of unity in a characteristic-zero field (`1 ≤ M`). -/
theorem eval_eq_one_iff_isOne {K : Type*} [Field K] [CharZero K]
    {ζ : Kˣ} {M : ℕ} (hM : 1 ≤ M) (hζ : IsPrimitiveRoot (ζ : K) M) (x : SignedLabel) :
    x.eval ζ = 1 ↔ x.isOne M = true := by
  have hM0 : (M == 0) = false := beq_false_of_ne (by omega)
  have hpow : ζ ^ M = 1 := Units.ext (by simpa using hζ.pow_eq_one)
  have hr_lt : x.exp % M < M := Nat.mod_lt _ (by omega)
  have hzr : ζ ^ x.exp = ζ ^ (x.exp % M) := (pow_mod_of_pow_eq_one hpow x.exp).symm
  unfold eval isOne
  rw [hM0, ite_eq_right_iff.mpr (fun h ↦ absurd h Bool.false_ne_true), hzr]
  cases hx : x.neg
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Bool.not_false, beq_iff_eq]
    constructor
    · intro h1
      have hK : (ζ : K) ^ (x.exp % M) = 1 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h1
      exact Nat.eq_zero_of_dvd_of_lt (hζ.dvd_of_pow_eq_one _ hK) hr_lt
    · intro h0
      rw [h0, pow_zero]
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq]
    have hiff : (-1 : Kˣ) * ζ ^ (x.exp % M) = 1 ↔ (ζ : K) ^ (x.exp % M) = -1 := by
      rw [← Units.val_inj, Units.val_mul, Units.val_neg, Units.val_one, Units.val_pow_eq_pow_val,
        neg_one_mul, neg_eq_iff_eq_neg]
    rw [hiff]
    constructor
    · intro hm1
      have hsq : (ζ : K) ^ (2 * (x.exp % M)) = 1 := by
        rw [mul_comm, pow_mul, hm1, neg_one_sq]
      have hdvd : M ∣ 2 * (x.exp % M) := hζ.dvd_of_pow_eq_one _ hsq
      rcases hdvd with ⟨q, hq⟩
      have hq_lt : q < 2 := by nlinarith
      have hq_cases : q = 0 ∨ q = 1 := by omega
      rcases hq_cases with rfl | rfl
      · have hr0 : x.exp % M = 0 := by omega
        rw [hr0, pow_zero] at hm1
        have h2 : (2 : K) = 0 := by
          rw [← one_add_one_eq_two]
          nth_rw 2 [hm1]
          exact add_neg_cancel 1
        exact absurd h2 two_ne_zero
      · exact ⟨by omega, by omega⟩
    · rintro ⟨heven, hhalf⟩
      have h2r : 2 * (x.exp % M) = M := by omega
      have hr_pos : 0 < x.exp % M := by omega
      have hsq : ((ζ : K) ^ (x.exp % M)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, h2r, hζ.pow_eq_one]
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · have hdvd : M ∣ x.exp % M := hζ.dvd_of_pow_eq_one _ h1
        exact absurd (Nat.eq_zero_of_dvd_of_lt hdvd hr_lt) hr_pos.ne'
      · exact hm1

/-- Exact equivalence between evaluation equality `a.eval ζ = b.eval ζ` and `SignedLabel.eqb`
at a primitive `M`-th root of unity `ζ` in characteristic zero (`1 ≤ M`). -/
theorem eval_eq_iff_eqb {K : Type*} [Field K] [CharZero K]
    {ζ : Kˣ} {M : ℕ} (hM : 1 ≤ M) (hζ : IsPrimitiveRoot (ζ : K) M) (a b : SignedLabel) :
    a.eval ζ = b.eval ζ ↔ eqb M a b = true := by
  have hpow : ζ ^ M = 1 := Units.ext (by simpa using hζ.pow_eq_one)
  rw [eqb, ← eval_eq_one_iff_isOne hM hζ, eval_mul_of_pow_eq_one hpow,
    eval_inv_of_pow_eq_one hM hpow, mul_inv_eq_one]

/-- Exact equivalence between `SignedLabel.serreZeroB` and vanishing of the unit-group factors
`u^(m+1) = 1 ∨ u^m * mu = 1` at a primitive `M`-th root of unity (`1 ≤ M`). -/
theorem serreZeroB_iff {K : Type*} [Field K] [CharZero K]
    {ζ : Kˣ} {M : ℕ} (hM : 1 ≤ M) (hζ : IsPrimitiveRoot (ζ : K) M)
    (u mu : SignedLabel) (m : ℕ) :
    serreZeroB M u mu m = true ↔
      u.eval ζ ^ (m + 1) = 1 ∨ u.eval ζ ^ m * mu.eval ζ = 1 := by
  have hpow : ζ ^ M = 1 := Units.ext (by simpa using hζ.pow_eq_one)
  rw [serreZeroB, Bool.or_eq_true, ← eval_eq_one_iff_isOne hM hζ,
    ← eval_eq_one_iff_isOne hM hζ, eval_npow_of_pow_eq_one hpow,
    eval_mul_of_pow_eq_one hpow, eval_npow_of_pow_eq_one hpow]

end SignedLabel

/-! ### 2. Diagram reflection formulas and Serre-factor criteria -/

section ReflectionHelpers

/-- Minimal vanishing of `serreFactor q i j` at `m` (`i ≠ j`) gives both `IsAdmissibleAt q i j`
and `braidedCartanInt q i j = -(m : ℤ)`. -/
theorem isAdmissibleAt_and_braidedCartanInt_of_serreFactor {I R : Type*} [CommRing R]
    {q : Matrix I I R} {i j : I} (hij : i ≠ j) {m : ℕ}
    (hz : serreFactor q i j m = 0) (hmin : ∀ s < m, serreFactor q i j s ≠ 0) :
    IsAdmissibleAt q i j ∧ braidedCartanInt q i j = -(m : ℤ) :=
  ⟨(rootStringLen_eq_of_serreFactor_eq_zero hij hz hmin).1,
    braidedCartanInt_eq_neg_of_serreFactor_eq_zero hij hz hmin⟩

/-- Over a domain `K`, when `q i i ≠ 1`, `serreFactor q i j m = 0` holds iff `q i i ^ (m + 1) = 1`
or `q i i ^ m * mutualBraiding q i j = 1` (via `(u - 1) * qInt u (m + 1) = u ^ (m + 1) - 1`). -/
theorem serreFactor_eq_zero_iff_pow_or_mul {I K : Type*} [CommRing K] [IsDomain K]
    {q : Matrix I I K} {i j : I} (hq : q i i ≠ 1) (m : ℕ) :
    serreFactor q i j m = 0 ↔
      q i i ^ (m + 1) = 1 ∨ q i i ^ m * mutualBraiding q i j = 1 := by
  rw [serreFactor_def, mul_eq_zero, qInt_eq_zero_iff_pow_eq_one hq, sub_eq_zero]
  exact or_congr Iff.rfl eq_comm

/-- Vertex-label formula for `ofBraiding (reflectBraiding i c q)` when `c i = 2`. -/
theorem ofBraiding_reflectBraiding_vertexLabel {I G : Type*} [DecidableEq I] [CommGroup G]
    (q : Matrix I I G) {i : I} {c : I → ℤ} (hci : c i = 2) (j : I) :
    (ofBraiding (reflectBraiding i c q)).vertexLabel j =
      if j = i then (ofBraiding q).vertexLabel i
      else (ofBraiding q).vertexLabel j * (ofBraiding q).vertexLabel i ^ (c j ^ 2) *
        ((ofBraiding q).edgeLabel i j) ^ (-c j) := by
  rw [ofBraiding_vertexLabel]
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte, ofBraiding_vertexLabel, reflectBraiding_self_self hci]
  · have hij : i ≠ j := Ne.symm hji
    simp only [hji, ↓reduceIte, ofBraiding_vertexLabel, ofBraiding_edgeLabel_of_ne q hij,
      reflectBraiding_diag]

/-- Off-diagonal edge-label formula for `ofBraiding (reflectBraiding i c q)` when `c i = 2` and
`j ≠ k`. -/
theorem ofBraiding_reflectBraiding_edgeLabel_of_ne {I G : Type*} [DecidableEq I]
    [CommGroup G] (q : Matrix I I G) {i : I} {c : I → ℤ} (hci : c i = 2) {j k : I}
    (hjk : j ≠ k) :
    (ofBraiding (reflectBraiding i c q)).edgeLabel j k =
      if j = i then (ofBraiding q).vertexLabel i ^ (2 * c k) * ((ofBraiding q).edgeLabel i k)⁻¹
      else if k = i then
        (ofBraiding q).vertexLabel i ^ (2 * c j) * ((ofBraiding q).edgeLabel j i)⁻¹
      else (ofBraiding q).edgeLabel j k * (ofBraiding q).vertexLabel i ^ (2 * c j * c k) *
        ((ofBraiding q).edgeLabel i k) ^ (-c j) * ((ofBraiding q).edgeLabel i j) ^ (-c k) := by
  rw [ofBraiding_edgeLabel_of_ne _ hjk]
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte, ofBraiding_vertexLabel, ofBraiding_edgeLabel_of_ne q hjk,
      mutualBraiding_reflectBraiding_self_left hci]
  · simp only [hji, ↓reduceIte]
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte, ofBraiding_vertexLabel, ofBraiding_edgeLabel_of_ne q hjk,
        mutualBraiding_reflectBraiding_self_right hci]
    · have hij : i ≠ j := Ne.symm hji
      have hik : i ≠ k := Ne.symm hki
      simp only [hki, ↓reduceIte, ofBraiding_edgeLabel_of_ne q hjk, ofBraiding_vertexLabel,
        ofBraiding_edgeLabel_of_ne q hik, ofBraiding_edgeLabel_of_ne q hij,
        mutualBraiding_reflectBraiding]

end ReflectionHelpers

/-! ### 3. Generic finite-chamber arithmeticity theorem -/

section FiniteChamber

private lemma isTwistEquiv_valMatrix {I K : Type*} [CommSemiring K] {q₁ q₂ : Matrix I I Kˣ}
    (h : IsTwistEquiv q₁ q₂) : IsTwistEquiv (valMatrix q₁) (valMatrix q₂) := by
  rw [isTwistEquiv_iff] at h ⊢
  refine ⟨fun i ↦ congrArg Units.val (h.1 i), fun i j ↦ ?_⟩
  rw [mutualBraiding_valMatrix, mutualBraiding_valMatrix, h.2 i j]

/-- **Generic Finite-Chamber Arithmeticity Theorem**: a finite collection of generalized Dynkin
diagrams `chamber : Fin C → GeneralizedDynkinDiagram (Fin n) Kˣ` is arithmetic at every chamber
`t : Fin C` whenever every chamber has non-`1` vertex labels, admissible off-diagonal entries
matching `cartan`, diagram reflections closing along `trans`, and finite root sets `roots`
containing all simple coordinate vectors and closed backward under `trans`. -/
theorem isArithmetic_of_finite_chamber {n C : ℕ} {K : Type*} [Field K]
    (chamber : Fin C → GeneralizedDynkinDiagram (Fin n) Kˣ)
    (cartan : Fin C → Fin n → Fin n → ℤ)
    (trans : Fin C → Fin n → Fin C)
    (roots : Fin C → Finset (Fin n → ℤ))
    (hdiag : ∀ t i, (chamber t).vertexLabel i ≠ 1)
    (hcart_self : ∀ t i, cartan t i i = 2)
    (hadm : ∀ t i j, i ≠ j →
      IsAdmissibleAt (valMatrix (chamber t).toUpperBraiding) i j ∧
      braidedCartanInt (valMatrix (chamber t).toUpperBraiding) i j = cartan t i j)
    (hrefl : ∀ t i,
      ofBraiding (reflectBraiding i (cartan t i) (chamber t).toUpperBraiding) =
        chamber (trans t i))
    (hsingle : ∀ t j, (fun k : Fin n ↦ if k = j then (1 : ℤ) else 0) ∈ roots t)
    (hclosed : ∀ t i v, v ∈ roots (trans t i) →
      (fun k : Fin n ↦ v k - if k = i then ∑ a : Fin n, v a * cartan t i a else 0) ∈
        roots t)
    (t : Fin C) :
    (chamber t).IsArithmetic := by
  have hcart_eq : ∀ s i j,
      braidedCartanInt (valMatrix (chamber s).toUpperBraiding) i j = cartan s i j := by
    intro s i j
    by_cases hij : i = j
    · subst hij; rw [braidedCartanInt_self, hcart_self]
    · exact (hadm s i j hij).2
  have hstep : ∀ s i,
      IsTwistEquiv (reflMatrix (chamber s).toUpperBraiding i)
        (chamber (trans s i)).toUpperBraiding := by
    intro s i
    rw [← ofBraiding_eq_iff_isTwistEquiv, ofBraiding_toUpperBraiding]
    have hrow : braidedCartanInt (valMatrix (chamber s).toUpperBraiding) i = cartan s i :=
      funext (hcart_eq s i)
    change ofBraiding
      (reflectBraiding i (braidedCartanInt (valMatrix (chamber s).toUpperBraiding) i)
        (chamber s).toUpperBraiding) = chamber (trans s i)
    rw [hrow]
    exact hrefl s i
  have hword : ∀ (w : List (Fin n)) (s : Fin C),
      ∃ s' : Fin C,
        IsTwistEquiv (reflMatrixWord (chamber s).toUpperBraiding w)
          (chamber s').toUpperBraiding := by
    intro w
    induction w with
    | nil => intro s; exact ⟨s, IsTwistEquiv.refl _⟩
    | cons i w ih =>
      intro s
      obtain ⟨s', hs'⟩ := ih (trans s i)
      exact ⟨s', ((hstep s i).reflMatrixWord w).trans hs'⟩
  rw [isArithmetic_iff_toUpperBraiding, isArithmeticBraiding_iff]
  refine ⟨fun w i j ↦ ?_, fun w i ↦ ?_, ?_⟩
  · obtain ⟨s', hs'⟩ := hword w t
    rw [(isTwistEquiv_valMatrix hs').isAdmissibleAt_iff]
    by_cases hij : i = j
    · subst hij; exact isAdmissibleAt_self _ i
    · exact (hadm s' i j hij).1
  · obtain ⟨s', hs'⟩ := hword w t
    rw [(isTwistEquiv_iff.mp hs').1 i, toUpperBraiding_apply_self]
    exact hdiag s' i
  · let rootSet : Finset (Fin n →₀ ℤ) :=
      (roots t).image Finsupp.equivFunOnFinite.symm
    refine rootSet.finite_toSet.subset ?_
    intro v hv
    rcases mem_weylRealRoots_iff.mp hv with ⟨w, j, rfl⟩
    have hmem : ∀ (l : List (Fin n)) (s : Fin C) (q' : Matrix (Fin n) (Fin n) Kˣ),
        IsTwistEquiv q' (chamber s).toUpperBraiding →
        ∀ u : Fin n →₀ ℤ, (∀ r : Fin C, (fun k ↦ u k) ∈ roots r) →
        (fun k ↦ reflectVecWord q' l u k) ∈ roots s := by
      intro l
      induction l with
      | nil => intro s _ _ u hu; exact hu s
      | cons i l ih =>
        intro s q' htw u hu
        have htw_next : IsTwistEquiv (reflMatrix q' i) (chamber (trans s i)).toUpperBraiding :=
          (htw.reflMatrix i).trans (hstep s i)
        have hu_next := ih (trans s i) (reflMatrix q' i) htw_next u hu
        have hc_eq : braidedCartanMatrix (valMatrix q') i = cartan s i := by
          rw [congrFun (isTwistEquiv_valMatrix htw).braidedCartanMatrix_eq i]
          exact funext (hcart_eq s i)
        rw [reflectVecWord_cons, hc_eq]
        have hfn : (fun k ↦ reflectVec i (cartan s i) (reflectVecWord (reflMatrix q' i) l u) k) =
            fun k ↦ reflectVecWord (reflMatrix q' i) l u k -
              if k = i then ∑ a : Fin n, reflectVecWord (reflMatrix q' i) l u a * cartan s i a
              else 0 := by
          ext k
          rw [reflectVec_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
          by_cases hki : k = i
          · subst hki; simp
          · have hik : i ≠ k := Ne.symm hki
            simp [hki, hik]
        rw [hfn]
        exact hclosed s i _ hu_next
    have hin :
        (fun k ↦ reflectVecWord (chamber t).toUpperBraiding w (Finsupp.single j 1) k) ∈
          roots t := by
      refine hmem w t _ (IsTwistEquiv.refl _) (Finsupp.single j 1) fun r ↦ ?_
      simpa only [Finsupp.single_apply, eq_comm] using hsingle r j
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨fun k ↦ reflectVecWord (chamber t).toUpperBraiding w (Finsupp.single j 1) k,
      hin, Finsupp.equivFunOnFinite.symm_apply_apply _⟩

end FiniteChamber

/-! ### 4. List-backed chamber specifications and `decide`-verifiable arithmeticity -/

/-- Simple coordinate root vector `e_j` of length `n` in `List ℤ`. -/
@[expose]
def singleRoot (n j : ℕ) : List ℤ :=
  (List.range n).map fun k ↦ if k == j then (1 : ℤ) else 0

/-- `List`-backed finite chamber specification with symbolic `SignedLabel` vertex and edge
labels, Cartan matrices, transition table, and explicit root lists per chamber. -/
@[ext]
structure SignedChamberSpec where
  /-- Table of vertex labels `diagTbl[t][i]`. -/
  diagTbl : List (List SignedLabel)
  /-- Table of mutual braiding edge labels `edgeTbl[t][i][j]`. -/
  edgeTbl : List (List (List SignedLabel))
  /-- Table of Cartan integers `cartanTbl[t][i][j]`. -/
  cartanTbl : List (List (List ℤ))
  /-- Table of chamber transitions `transTbl[t][i]`. -/
  transTbl : List (List ℕ)
  /-- Table of real root vectors `rootsTbl[t]` as lists of length `n`. -/
  rootsTbl : List (List (List ℤ))
  deriving DecidableEq, Repr

namespace SignedChamberSpec

/-- Vertex label at chamber `t` and vertex `i`, defaulting to `SignedLabel.one`. -/
@[expose]
def getDiag (spec : SignedChamberSpec) (t i : ℕ) : SignedLabel :=
  (spec.diagTbl.getD t []).getD i SignedLabel.one

/-- Edge label at chamber `t` and vertices `i, j`, defaulting to `SignedLabel.one`. -/
@[expose]
def getEdge (spec : SignedChamberSpec) (t i j : ℕ) : SignedLabel :=
  ((spec.edgeTbl.getD t []).getD i []).getD j SignedLabel.one

/-- Cartan integer at chamber `t` and vertices `i, j`, defaulting to `0`. -/
@[expose]
def getCartan (spec : SignedChamberSpec) (t i j : ℕ) : ℤ :=
  ((spec.cartanTbl.getD t []).getD i []).getD j 0

/-- Transition chamber index after reflecting chamber `t` at vertex `i`, defaulting to `0`. -/
@[expose]
def getTrans (spec : SignedChamberSpec) (t i : ℕ) : ℕ :=
  (spec.transTbl.getD t []).getD i 0

/-- List of root vectors stored for chamber `t`, defaulting to `[]`. -/
@[expose]
def getRoots (spec : SignedChamberSpec) (t : ℕ) : List (List ℤ) :=
  spec.rootsTbl.getD t []

/-- Computable symbolic vertex label at `j` after reflecting chamber `t` at vertex `i`. -/
@[expose]
def reflDiagStep (M : ℕ) (spec : SignedChamberSpec) (t i j : ℕ) : SignedLabel :=
  if j == i then spec.getDiag t i
  else
    let c := spec.getCartan t i j
    let dj := spec.getDiag t j
    let di := spec.getDiag t i
    let eij := spec.getEdge t i j
    SignedLabel.mul M (SignedLabel.mul M dj (di.zpow M (c * c))) (eij.zpow M (-c))

/-- Computable symbolic edge label between `j` and `k` (`j ≠ k`) after reflecting chamber `t` at
vertex `i`. -/
@[expose]
def reflEdgeStep (M : ℕ) (spec : SignedChamberSpec) (t i j k : ℕ) : SignedLabel :=
  let di := spec.getDiag t i
  let cj := spec.getCartan t i j
  let ck := spec.getCartan t i k
  if j == i then
    SignedLabel.mul M (di.zpow M (2 * ck)) ((spec.getEdge t i k).inv M)
  else if k == i then
    SignedLabel.mul M (di.zpow M (2 * cj)) ((spec.getEdge t j i).inv M)
  else
    let ejk := spec.getEdge t j k
    let eik := spec.getEdge t i k
    let eij := spec.getEdge t i j
    SignedLabel.mul M
      (SignedLabel.mul M
        (SignedLabel.mul M ejk (di.zpow M (2 * cj * ck)))
        (eik.zpow M (-cj)))
      (eij.zpow M (-ck))

/-- Computable root-vector reflection `v ↦ v - (v · c_{t,i}) e_i` on length-`n` `List ℤ`
vectors. -/
@[expose]
def reflListVec (spec : SignedChamberSpec) (n t i : ℕ) (v : List ℤ) : List ℤ :=
  let ci := (spec.cartanTbl.getD t []).getD i []
  let dot := ((List.range n).map fun a ↦ v.getD a 0 * ci.getD a 0).sum
  (List.range n).map fun k ↦ v.getD k 0 - if k == i then dot else 0

/-- Pure `Bool`/`Nat`/`Int`/`List` kernel verifier checking positivity (`0 < n, C, M`), non-`1`
vertex labels, edge symmetry, Serre-factor admissibility matching `cartanTbl`, reflection closure
under `transTbl`, simple root containment, and backward root-set closure. -/
@[expose]
def check (n C M : ℕ) (spec : SignedChamberSpec) : Bool :=
  (n != 0 && C != 0 && M != 0) &&
  (List.range C).all fun t ↦
    let rootsT := spec.getRoots t
    (List.range n).all fun i ↦
      Bool.not ((spec.getDiag t i).isOne M) &&
      rootsT.contains (singleRoot n i) &&
      let t' := spec.getTrans t i
      Nat.blt t' C &&
      ((List.range n).all fun j ↦
        SignedLabel.eqb M (spec.getEdge t i j) (spec.getEdge t j i) &&
        (if i == j then
          spec.getCartan t i j == 2
        else
          match spec.getCartan t i j with
          | Int.ofNat 0 => SignedLabel.serreZeroB M (spec.getDiag t i) (spec.getEdge t i j) 0
          | Int.ofNat (_ + 1) => false
          | Int.negSucc k =>
            let m := k + 1
            let di := spec.getDiag t i
            let eij := spec.getEdge t i j
            SignedLabel.serreZeroB M di eij m &&
              (List.range m).all fun s ↦ Bool.not (SignedLabel.serreZeroB M di eij s)) &&
        SignedLabel.eqb M (spec.reflDiagStep M t i j) (spec.getDiag t' j) &&
        ((List.range n).all fun k ↦
          j == k || SignedLabel.eqb M (spec.reflEdgeStep M t i j k) (spec.getEdge t' j k))) &&
      ((spec.getRoots t').all fun v ↦
        (v.length == n) && rootsT.contains (spec.reflListVec n t i v))

/-- Generalized Dynkin diagram realized by chamber `t : Fin C` of `spec` at `ζ : Kˣ`. -/
@[expose]
def toGDD (n C : ℕ) {K : Type*} [CommRing K] (spec : SignedChamberSpec)
    (ζ : Kˣ) (t : Fin C) : GeneralizedDynkinDiagram (Fin n) Kˣ where
  vertexLabel i := (spec.getDiag t.val i.val).eval ζ
  edgeLabel i j :=
    if i == j then 1
    else if i.val < j.val then (spec.getEdge t.val i.val j.val).eval ζ
    else (spec.getEdge t.val j.val i.val).eval ζ
  edgeLabel_self i := by simp
  edgeLabel_symm i j := by
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · have hnot : ¬ j.val < i.val := Nat.not_lt.mpr (Nat.le_of_lt hlt)
        simp [hij, hji, hlt, hnot]
      · have hnot : ¬ i.val < j.val := Nat.not_lt.mpr (Nat.le_of_lt hgt)
        simp [hij, hji, hgt, hnot]

@[simp]
theorem toGDD_vertexLabel (n C : ℕ) {K : Type*} [CommRing K] (spec : SignedChamberSpec)
    (ζ : Kˣ) (t : Fin C) (i : Fin n) :
    (spec.toGDD n C ζ t).vertexLabel i = (spec.getDiag t.val i.val).eval ζ := rfl

theorem toGDD_edgeLabel_of_lt (n C : ℕ) {K : Type*} [CommRing K] (spec : SignedChamberSpec)
    (ζ : Kˣ) (t : Fin C) {i j : Fin n} (hij : i.val < j.val) :
    (spec.toGDD n C ζ t).edgeLabel i j = (spec.getEdge t.val i.val j.val).eval ζ := by
  have hne : (i == j) = false := beq_false_of_ne (Fin.ne_of_val_ne hij.ne)
  simp only [toGDD, hne, Bool.false_eq_true, ↓reduceIte, hij]

theorem toGDD_edgeLabel_of_ne_of_eqb (n C M : ℕ) {K : Type*} [Field K] [CharZero K]
    (spec : SignedChamberSpec) {ζ : Kˣ} (hM : 1 ≤ M) (hζ : IsPrimitiveRoot (ζ : K) M)
    (t : Fin C) {i j : Fin n} (hij : i ≠ j)
    (heqb : SignedLabel.eqb M (spec.getEdge t.val i.val j.val)
        (spec.getEdge t.val j.val i.val) = true) :
    (spec.toGDD n C ζ t).edgeLabel i j = (spec.getEdge t.val i.val j.val).eval ζ := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact toGDD_edgeLabel_of_lt n C spec ζ t hlt
  · have hne : (i == j) = false := beq_false_of_ne hij
    have hnot : ¬ i.val < j.val := Nat.not_lt.mpr (Nat.le_of_lt hgt)
    have heq := (SignedLabel.eval_eq_iff_eqb hM hζ _ _).mpr heqb
    simp only [toGDD, hne, Bool.false_eq_true, ↓reduceIte, hnot, heq]

end SignedChamberSpec

private lemma list_sum_map_range (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ a : Fin n, f a.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, ih, Fin.sum_univ_castSucc]
    rfl

private lemma list_getD_map_range {α : Type*} (f : ℕ → α) (d : α) {n k : ℕ} (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  simp [List.getD_eq_getElem?_getD, hk]

private def listToFinVec (n : ℕ) (v : List ℤ) : Fin n → ℤ :=
  fun k ↦ v.getD k.val 0

private def specRootFinset (n : ℕ) (spec : SignedChamberSpec) (t : ℕ) :
    Finset (Fin n → ℤ) :=
  (spec.getRoots t).toFinset.image (listToFinVec n)

/-- **Kernel-Verified Finite-Chamber Arithmeticity**: if `spec.check n C M = true`, then for
every characteristic-zero field `K`, primitive `M`-th root of unity `ζ : Kˣ`, and chamber
`t : Fin C`, the diagram `spec.toGDD n C ζ t` is arithmetic under standard Lean axioms alone. -/
theorem isArithmetic_of_signedChamberSpec (n C M : ℕ) (spec : SignedChamberSpec)
    (hval : spec.check n C M = true) {K : Type*} [Field K] [CharZero K]
    {ζ : Kˣ} (hζ : IsPrimitiveRoot (ζ : K) M) (t : Fin C) :
    (spec.toGDD n C ζ t).IsArithmetic := by
  rw [SignedChamberSpec.check, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    bne_iff_ne, bne_iff_ne, bne_iff_ne, List.all_eq_true] at hval
  rcases hval with ⟨⟨⟨_, _⟩, hM_ne⟩, hchambers⟩
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM_ne
  have hpow : ζ ^ M = 1 := Units.ext (by simpa using hζ.pow_eq_one)
  have ht_spec : ∀ (s : Fin C) (i : Fin n),
      ((spec.getDiag s.val i.val).isOne M = false) ∧
      ((spec.getRoots s.val).contains (singleRoot n i.val) = true) ∧
      (spec.getTrans s.val i.val < C) ∧
      (∀ j : Fin n,
        (SignedLabel.eqb M (spec.getEdge s.val i.val j.val) (spec.getEdge s.val j.val i.val) =
            true) ∧
        (if i = j then spec.getCartan s.val i.val j.val = 2
         else match spec.getCartan s.val i.val j.val with
           | Int.ofNat 0 =>
             SignedLabel.serreZeroB M (spec.getDiag s.val i.val)
                 (spec.getEdge s.val i.val j.val) 0 = true
           | Int.ofNat (_ + 1) => False
           | Int.negSucc k =>
             let m := k + 1
             SignedLabel.serreZeroB M (spec.getDiag s.val i.val)
                 (spec.getEdge s.val i.val j.val) m = true ∧
             ∀ r < m,
               SignedLabel.serreZeroB M (spec.getDiag s.val i.val)
                   (spec.getEdge s.val i.val j.val) r =
                 false) ∧
        (SignedLabel.eqb M (spec.reflDiagStep M s.val i.val j.val)
          (spec.getDiag (spec.getTrans s.val i.val) j.val) = true) ∧
        (∀ k : Fin n, j ≠ k →
          SignedLabel.eqb M (spec.reflEdgeStep M s.val i.val j.val k.val)
            (spec.getEdge (spec.getTrans s.val i.val) j.val k.val) = true)) ∧
      (∀ v ∈ spec.getRoots (spec.getTrans s.val i.val),
        v.length = n ∧
            (spec.getRoots s.val).contains (spec.reflListVec n s.val i.val v) = true) := by
    intro s i
    have hs := hchambers s.val (List.mem_range.mpr s.isLt)
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at hs
    obtain ⟨⟨hdiag, hsingle⟩, ⟨htrans, hrows⟩, hroots⟩ := hs i.val i.isLt
    refine ⟨by simpa using hdiag, hsingle, Nat.blt_eq.mp htrans, fun j ↦ ?_,
      fun v hv ↦ ?_⟩
    · obtain ⟨⟨⟨heqb, hcart⟩, hreflD⟩, hreflE⟩ := hrows j.val j.isLt
      refine ⟨heqb, ?_, hreflD, fun k hjk ↦ ?_⟩
      · by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, beq_self_eq_true, beq_iff_eq] at hcart ⊢
          exact hcart
        · have hijv : (i.val == j.val) = false := beq_false_of_ne (Fin.val_ne_of_ne hij)
          simp only [hij, ↓reduceIte, hijv, Bool.false_eq_true] at hcart ⊢
          cases hc : spec.getCartan s.val i.val j.val with
          | ofNat u =>
            cases u with
            | zero => rw [hc] at hcart; exact hcart
            | succ u => rw [hc] at hcart; exact Bool.noConfusion hcart
          | negSucc k =>
            rw [hc] at hcart
            simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range,
              Bool.not_eq_true'] at hcart
            exact ⟨hcart.1, fun r hr ↦ hcart.2 r hr⟩
      · have hjk' := hreflE k.val k.isLt
        have hjkv : (j.val == k.val) = false := beq_false_of_ne (Fin.val_ne_of_ne hjk)
        simpa [hjkv] using hjk'
    · have hv' := hroots v hv
      exact ⟨beq_iff_eq.mp hv'.1, hv'.2⟩
  let chamber : Fin C → GeneralizedDynkinDiagram (Fin n) Kˣ := spec.toGDD n C ζ
  let cartan : Fin C → Fin n → Fin n → ℤ := fun s i j ↦ spec.getCartan s.val i.val j.val
  let trans : Fin C → Fin n → Fin C := fun s i ↦ ⟨spec.getTrans s.val i.val, (ht_spec s i).2.2.1⟩
  let roots : Fin C → Finset (Fin n → ℤ) := fun s ↦ specRootFinset n spec s.val
  have hdiag : ∀ s i, (chamber s).vertexLabel i ≠ 1 := by
    intro s i h1
    have hnot : (spec.getDiag s.val i.val).isOne M = false := (ht_spec s i).1
    rw [SignedChamberSpec.toGDD_vertexLabel, SignedLabel.eval_eq_one_iff_isOne hM hζ] at h1
    rw [h1] at hnot
    exact Bool.noConfusion hnot
  have hcart_self : ∀ s i, cartan s i i = 2 := by
    intro s i
    simpa [cartan] using (ht_spec s i).2.2.2.1 i |>.2.1
  have hadm : ∀ s i j, i ≠ j →
      IsAdmissibleAt (valMatrix (chamber s).toUpperBraiding) i j ∧
      braidedCartanInt (valMatrix (chamber s).toUpperBraiding) i j = cartan s i j := by
    intro s i j hij
    let Q := (chamber s).toUpperBraiding
    have hqii : valMatrix Q i i ≠ 1 := by
      intro h1
      apply hdiag s i
      apply Units.ext
      simpa [Q, valMatrix_apply, toUpperBraiding_apply_self] using h1
    have hq_diag : Q i i = (spec.getDiag s.val i.val).eval ζ := by
      simp [Q, chamber, toUpperBraiding_apply_self]
    have hq_mut : mutualBraiding Q i j = (spec.getEdge s.val i.val j.val).eval ζ := by
      rw [mutualBraiding_toUpperBraiding_of_ne _ hij]
      exact SignedChamberSpec.toGDD_edgeLabel_of_ne_of_eqb n C M spec hM hζ s hij
        ((ht_spec s i).2.2.2.1 j).1
    have hserre_iff : ∀ r : ℕ, serreFactor (valMatrix Q) i j r = 0 ↔
        SignedLabel.serreZeroB M (spec.getDiag s.val i.val) (spec.getEdge s.val i.val j.val) r =
            true := by
      intro r
      rw [serreFactor_eq_zero_iff_pow_or_mul hqii r, valMatrix_apply, mutualBraiding_valMatrix,
        hq_diag, hq_mut, SignedLabel.serreZeroB_iff hM hζ]
      simp only [← Units.val_inj, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one]
    have hc := ((ht_spec s i).2.2.2.1 j).2.1
    simp only [hij, ↓reduceIte] at hc
    cases hc_val : cartan s i j with
    | ofNat u =>
      cases u with
      | zero =>
        have hc0 : spec.getCartan s.val i.val j.val = Int.ofNat 0 := hc_val
        simp only [hc0] at hc
        have hz := (hserre_iff 0).mpr hc
        exact isAdmissibleAt_and_braidedCartanInt_of_serreFactor hij hz (fun _ hs ↦ by omega)
      | succ u =>
        have hcu : spec.getCartan s.val i.val j.val = Int.ofNat (u + 1) := hc_val
        simp only [hcu] at hc
    | negSucc k =>
      have hck : spec.getCartan s.val i.val j.val = Int.negSucc k := hc_val
      simp only [hck] at hc
      have hz := (hserre_iff (k + 1)).mpr hc.1
      have hmin : ∀ r < k + 1, serreFactor (valMatrix Q) i j r ≠ 0 := by
        intro r hr h0
        have htrue := (hserre_iff r).mp h0
        have hfalse := hc.2 r hr
        rw [htrue] at hfalse
        exact Bool.noConfusion hfalse
      have hadm_res := isAdmissibleAt_and_braidedCartanInt_of_serreFactor hij hz hmin
      refine ⟨hadm_res.1, ?_⟩
      rw [hadm_res.2]
      rfl
  have hrefl : ∀ s i,
      ofBraiding (reflectBraiding i (cartan s i) (chamber s).toUpperBraiding) =
        chamber (trans s i) := by
    intro s i
    have hci : cartan s i i = 2 := hcart_self s i
    refine GeneralizedDynkinDiagram.ext (funext fun j ↦ ?_) (funext fun j ↦ funext fun k ↦ ?_)
    · rw [ofBraiding_reflectBraiding_vertexLabel _ hci j, ofBraiding_toUpperBraiding]
      have hdiag_step :
          (spec.reflDiagStep M s.val i.val j.val).eval ζ =
            if j = i then (chamber s).vertexLabel i
            else (chamber s).vertexLabel j * (chamber s).vertexLabel i ^ (cartan s i j ^ 2) *
              ((chamber s).edgeLabel i j) ^ (-cartan s i j) := by
        unfold SignedChamberSpec.reflDiagStep
        by_cases hji : j = i
        · subst hji
          simp [chamber]
        · have hjiv : (j.val == i.val) = false := beq_false_of_ne (Fin.val_ne_of_ne hji)
          have hij : i ≠ j := Ne.symm hji
          have hedge := SignedChamberSpec.toGDD_edgeLabel_of_ne_of_eqb n C M spec hM hζ s hij
            ((ht_spec s i).2.2.2.1 j).1
          simp only [hjiv, Bool.false_eq_true, ↓reduceIte, hji,
            SignedLabel.eval_mul_of_pow_eq_one hpow,
            SignedLabel.eval_zpow_of_pow_eq_one hM hpow, chamber,
            SignedChamberSpec.toGDD_vertexLabel, hedge, cartan, sq]
      rw [← hdiag_step]
      have heqb := ((ht_spec s i).2.2.2.1 j).2.2.1
      exact (SignedLabel.eval_eq_iff_eqb hM hζ _ _).mpr heqb
    · by_cases hjk : j = k
      · subst hjk
        rw [edgeLabel_self, edgeLabel_self]
      · rw [ofBraiding_reflectBraiding_edgeLabel_of_ne _ hci hjk, ofBraiding_toUpperBraiding]
        have hedge_step :
            (spec.reflEdgeStep M s.val i.val j.val k.val).eval ζ =
              if j = i then
                (chamber s).vertexLabel i ^ (2 * cartan s i k) * ((chamber s).edgeLabel i k)⁻¹
              else if k = i then
                (chamber s).vertexLabel i ^ (2 * cartan s i j) * ((chamber s).edgeLabel j i)⁻¹
              else
                (chamber s).edgeLabel j k *
                  (chamber s).vertexLabel i ^ (2 * cartan s i j * cartan s i k) *
                  ((chamber s).edgeLabel i k) ^ (-cartan s i j) *
                  ((chamber s).edgeLabel i j) ^ (-cartan s i k) := by
          unfold SignedChamberSpec.reflEdgeStep
          by_cases hji : j = i
          · subst hji
            have hik : j ≠ k := hjk
            have hedge := SignedChamberSpec.toGDD_edgeLabel_of_ne_of_eqb n C M spec hM hζ s hik
              ((ht_spec s j).2.2.2.1 k).1
            simp only [beq_self_eq_true, ↓reduceIte, SignedLabel.eval_mul_of_pow_eq_one hpow,
              SignedLabel.eval_zpow_of_pow_eq_one hM hpow,
              SignedLabel.eval_inv_of_pow_eq_one hM hpow, chamber,
              SignedChamberSpec.toGDD_vertexLabel, hedge, cartan]
          · have hjiv : (j.val == i.val) = false := beq_false_of_ne (Fin.val_ne_of_ne hji)
            by_cases hki : k = i
            · subst hki
              have hedge_ji := SignedChamberSpec.toGDD_edgeLabel_of_ne_of_eqb n C M spec hM hζ s
                hji ((ht_spec s j).2.2.2.1 k).1
              simp only [hjiv, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hji,
                SignedLabel.eval_mul_of_pow_eq_one hpow,
                SignedLabel.eval_zpow_of_pow_eq_one hM hpow,
                SignedLabel.eval_inv_of_pow_eq_one hM hpow, chamber,
                SignedChamberSpec.toGDD_vertexLabel, hedge_ji, cartan]
            · have hkiv : (k.val == i.val) = false := beq_false_of_ne (Fin.val_ne_of_ne hki)
              have hij : i ≠ j := Ne.symm hji
              have hik : i ≠ k := Ne.symm hki
              have he_jk := SignedChamberSpec.toGDD_edgeLabel_of_ne_of_eqb n C M spec hM hζ s hjk
                ((ht_spec s j).2.2.2.1 k).1
              have he_ik := SignedChamberSpec.toGDD_edgeLabel_of_ne_of_eqb n C M spec hM hζ s hik
                ((ht_spec s i).2.2.2.1 k).1
              have he_ij := SignedChamberSpec.toGDD_edgeLabel_of_ne_of_eqb n C M spec hM hζ s hij
                ((ht_spec s i).2.2.2.1 j).1
              simp only [hjiv, hkiv, Bool.false_eq_true, ↓reduceIte, hji, hki,
                SignedLabel.eval_mul_of_pow_eq_one hpow,
                SignedLabel.eval_zpow_of_pow_eq_one hM hpow, chamber,
                SignedChamberSpec.toGDD_vertexLabel, he_jk, he_ik, he_ij, cartan]
        rw [← hedge_step]
        have heqb_step := ((ht_spec s i).2.2.2.1 j).2.2.2 k hjk
        have heqb_sym := ((ht_spec (trans s i) j).2.2.2.1 k).1
        have hstep_eq := (SignedLabel.eval_eq_iff_eqb hM hζ _ _).mpr heqb_step
        have hedge_tr := SignedChamberSpec.toGDD_edgeLabel_of_ne_of_eqb n C M spec hM hζ
          (trans s i) hjk heqb_sym
        exact hstep_eq.trans hedge_tr.symm
  have hsingle : ∀ s j, (fun k : Fin n ↦ if k = j then (1 : ℤ) else 0) ∈ roots s := by
    intro s j
    have hcont : singleRoot n j.val ∈ spec.getRoots s.val :=
      List.contains_iff_mem.mp (ht_spec s j).2.1
    change _ ∈ specRootFinset n spec s.val
    rw [specRootFinset, Finset.mem_image]
    refine ⟨singleRoot n j.val, List.mem_toFinset.mpr hcont, ?_⟩
    ext k
    rw [listToFinVec, singleRoot, list_getD_map_range _ 0 k.isLt]
    by_cases hkj : k = j
    · subst hkj; simp
    · have hkv : k.val ≠ j.val := Fin.val_ne_of_ne hkj
      simp [hkj, hkv]
  have hclosed : ∀ s i v, v ∈ roots (trans s i) →
      (fun k : Fin n ↦ v k - if k = i then ∑ a : Fin n, v a * cartan s i a else 0) ∈
        roots s := by
    intro s i v hv
    change v ∈ specRootFinset n spec (spec.getTrans s.val i.val) at hv
    rw [specRootFinset, Finset.mem_image] at hv
    rcases hv with ⟨l, hl_mem, rfl⟩
    have hl_list : l ∈ spec.getRoots (spec.getTrans s.val i.val) := List.mem_toFinset.mp hl_mem
    have hcont := List.contains_iff_mem.mp ((ht_spec s i).2.2.2.2 l hl_list).2
    change _ ∈ specRootFinset n spec s.val
    rw [specRootFinset, Finset.mem_image]
    refine ⟨spec.reflListVec n s.val i.val l, List.mem_toFinset.mpr hcont, ?_⟩
    ext k
    rw [listToFinVec, SignedChamberSpec.reflListVec, list_getD_map_range _ 0 k.isLt,
      list_sum_map_range]
    have hcart_a : ∀ a : Fin n,
        ((spec.cartanTbl.getD s.val []).getD i.val []).getD a.val 0 = cartan s i a :=
      fun _ ↦ rfl
    simp only [hcart_a]
    by_cases hki : k = i
    · subst hki; simp [listToFinVec, List.getD_eq_getElem?_getD]
    · have hkiv : k.val ≠ i.val := Fin.val_ne_of_ne hki
      simp [listToFinVec, hki, hkiv]
  exact isArithmetic_of_finite_chamber chamber cartan trans roots
    hdiag hcart_self hadm hrefl hsingle hclosed t

/-! ### 5. Kernel `decide` benchmark: rank-2 `M = 3` Type 4 (`[-ζ⁻¹] —(-ζ)— [ζ]`) -/

private def sampleType4M3Spec : SignedChamberSpec where
  diagTbl := [[⟨true, 2⟩, ⟨false, 1⟩]]
  edgeTbl := [[[⟨false, 0⟩, ⟨true, 1⟩], [⟨true, 1⟩, ⟨false, 0⟩]]]
  cartanTbl := [[[2, -1], [-2, 2]]]
  transTbl := [[0, 0]]
  rootsTbl :=
    [[[1, 0], [-1, 0], [0, 1], [0, -1], [1, 1], [-1, -1], [1, 2], [-1, -2]]]

example : sampleType4M3Spec.check 2 1 3 = true := by
  decide

example {K : Type*} [Field K] [CharZero K] {ζ : Kˣ} (hζ : IsPrimitiveRoot (ζ : K) 3) :
    (sampleType4M3Spec.toGDD 2 1 ζ 0).IsArithmetic :=
  isArithmetic_of_signedChamberSpec 2 1 3 sampleType4M3Spec (by decide) hζ 0

end PaperLib.NicholsAlgebra
