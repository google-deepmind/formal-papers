/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.CSSCode.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Hypergraph Product CSS Codes

This module formalizes the Tillich–Zémor hypergraph product construction of Calderbank–Shor–Steane
(CSS) quantum error-correcting codes from pairs of binary parity-check matrices
`H : Matrix B A (ZMod 2)` and `H' : Matrix B' A' (ZMod 2)`:

1. **Hypergraph product parity-check matrices and CSS code**:
   `QuantumCoding.CSSCode.hgpHX`, `QuantumCoding.CSSCode.hgpHZ`, and
   `QuantumCoding.CSSCode.hgpCode` on qubit index set `(A × A') ⊕ (B × B')`, `X`-check index set
   `A × B'`, and `Z`-check index set `B × A'`.
2. **Commutativity, check supports, weights, and degrees**:
   `QuantumCoding.CSSCode.hgpCode_commutes`, disjoint-sum decompositions of `xSupport` and
   `zSupport`, check-incidence fibers `xChecksOf` and `zChecksOf`, exact weight and degree
   formulas in terms of row and column Hamming weights, and `(d_v, d_c)`-biregular weight
   evaluations.
3. **Repetition parity-check matrix and planar surface code**:
   `QuantumCoding.CSSCode.repetitionParityCheck`, its full row rank `n`, and the planar surface
   code `QuantumCoding.CSSCode.surfaceCode` with commutativity and
   `1 ≤ (surfaceCode m n).logicalDim`.
4. **Rank and logical dimension bounds**:
   upper bounds on `hX.rank` and `hZ.rank`, lower bounds on `(hgpCode H H').logicalDim`, and the
   symmetric `(3, 4)`-biregular specialization (`25 * s ^ 2` qubits and `s ^ 2 ≤ logicalDim`).
5. **Cycle-intersection structure in the hypergraph product `Z`-Tanner graph**:
   short-cycle lifts along a column `a'` (preserving intersection patterns, check-weight parity,
   and resistance to `X`-check containment) and the 8-cycle product construction from length-4
   simple paths in girth `> 6` classical Tanner graphs.

## Main declarations

* `QuantumCoding.CSSCode.hgpHX`, `QuantumCoding.CSSCode.hgpHX_def`,
  `QuantumCoding.CSSCode.hgpHX_apply_inl`, `QuantumCoding.CSSCode.hgpHX_apply_inr`,
  `QuantumCoding.CSSCode.hgpHZ`, `QuantumCoding.CSSCode.hgpHZ_def`,
  `QuantumCoding.CSSCode.hgpHZ_apply_inl`, `QuantumCoding.CSSCode.hgpHZ_apply_inr`,
  `QuantumCoding.CSSCode.hgpCode`, `QuantumCoding.CSSCode.hgpCode_def`.
* `QuantumCoding.CSSCode.hgpCode_commutes`, `QuantumCoding.CSSCode.hgpCode_xSupport`,
  `QuantumCoding.CSSCode.hgpCode_zSupport`, `QuantumCoding.CSSCode.hgpCode_xChecksOf_inl`,
  `QuantumCoding.CSSCode.hgpCode_xChecksOf_inr`, `QuantumCoding.CSSCode.hgpCode_zChecksOf_inl`,
  `QuantumCoding.CSSCode.hgpCode_zChecksOf_inr`, `QuantumCoding.CSSCode.hgpCode_xCheckWeight`,
  `QuantumCoding.CSSCode.hgpCode_zCheckWeight`, `QuantumCoding.CSSCode.hgpCode_xCheckDegree_inl`,
  `QuantumCoding.CSSCode.hgpCode_xCheckDegree_inr`,
  `QuantumCoding.CSSCode.hgpCode_zCheckDegree_inl`,
  `QuantumCoding.CSSCode.hgpCode_zCheckDegree_inr`.
* `QuantumCoding.CSSCode.repetitionParityCheck`, `QuantumCoding.CSSCode.repetitionParityCheck_rank`,
  `QuantumCoding.CSSCode.surfaceCode`, `QuantumCoding.CSSCode.surfaceCode_commutes`,
  `QuantumCoding.CSSCode.surfaceCode_one_le_logicalDim`.
* `QuantumCoding.CSSCode.hgpCode_rank_hX_le`, `QuantumCoding.CSSCode.hgpCode_rank_hZ_le`,
  `QuantumCoding.CSSCode.hgpCode_logicalDim_ge`,
  `QuantumCoding.CSSCode.hgpCode_biregular34_logicalDim_ge`.
* `QuantumCoding.CSSCode.hgpCode_shortCycle_lift_inter_adj`,
  `QuantumCoding.CSSCode.hgpCode_shortCycle_lift_disjoint`,
  `QuantumCoding.CSSCode.hgpCode_shortCycle_lift_not_subset_xSupport`,
  `QuantumCoding.CSSCode.hgpEightCycleChecks`, `QuantumCoding.CSSCode.hgpEightCycleQubits`,
  `QuantumCoding.CSSCode.hgpEightCycle_zSupport_inter_adj`,
  `QuantumCoding.CSSCode.hgpEightCycle_zSupport_disjoint`,
  `QuantumCoding.CSSCode.hgpEightCycle_not_subset_xSupport`.

## References

* J.-P. Tillich and G. Zémor, "Quantum LDPC codes with positive rate and minimum distance
  proportional to the square root of the blocklength", *IEEE Trans. Inf. Theory* 60 (2014),
  no. 2, 1193–1202.
* A. Yu. Kitaev, "Fault-tolerant quantum computation by anyons", *Ann. Physics* 303 (2003),
  no. 1, 2–30.
* Shouzhen Gu, Mehdi Soleimanifar, *Power and Limitations of Linear Programming Decoder for
  Quantum LDPC Codes*, arXiv:2508.04769 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Matrix TauCeti

namespace QuantumCoding.CSSCode

/-! ### 1. Hypergraph Product Parity-Check Matrices and CSS Code -/

section HypergraphProductDef

variable {A B A' B' : Type*}

/-- The `X`-parity-check matrix `[I_A ⊗ H' | Hᵀ ⊗ I_{B'}]` of the hypergraph product of
`H : Matrix B A (ZMod 2)` and `H' : Matrix B' A' (ZMod 2)`. -/
def hgpHX [DecidableEq A] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2)) :
    Matrix (A × B') ((A × A') ⊕ (B × B')) (ZMod 2) :=
  Matrix.of fun
    | (a, b'), .inl (a₁, a') => if a = a₁ then H' b' a' else 0
    | (a, b'), .inr (b, b'₁) => if b' = b'₁ then H b a else 0

/-- Definitional expansion of `QuantumCoding.CSSCode.hgpHX`. -/
theorem hgpHX_def [DecidableEq A] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2)) :
    hgpHX H H' =
      Matrix.of fun
        | (a, b'), .inl (a₁, a') => if a = a₁ then H' b' a' else 0
        | (a, b'), .inr (b, b'₁) => if b' = b'₁ then H b a else 0 :=
  rfl

/-- Evaluation of `hgpHX H H'` on left-sector qubits `.inl (a₁, a')`. -/
@[simp, grind =]
theorem hgpHX_apply_inl [DecidableEq A] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (a : A) (b' : B') (a₁ : A) (a' : A') :
    hgpHX H H' (a, b') (.inl (a₁, a')) = if a = a₁ then H' b' a' else 0 :=
  rfl

/-- Evaluation of `hgpHX H H'` on right-sector qubits `.inr (b, b'₁)`. -/
@[simp, grind =]
theorem hgpHX_apply_inr [DecidableEq A] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (a : A) (b' : B') (b : B) (b'₁ : B') :
    hgpHX H H' (a, b') (.inr (b, b'₁)) = if b' = b'₁ then H b a else 0 :=
  rfl

/-- Diagonal evaluation of `hgpHX H H'` at `.inl (a, a')`. -/
theorem hgpHX_apply_inl_self [DecidableEq A] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (a : A) (b' : B') (a' : A') :
    hgpHX H H' (a, b') (.inl (a, a')) = H' b' a' := by
  simp

/-- Diagonal evaluation of `hgpHX H H'` at `.inr (b, b')`. -/
theorem hgpHX_apply_inr_self [DecidableEq A] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (a : A) (b' : B') (b : B) :
    hgpHX H H' (a, b') (.inr (b, b')) = H b a := by
  simp

/-- The `Z`-parity-check matrix `[H ⊗ I_{A'} | I_B ⊗ H'ᵀ]` of the hypergraph product of
`H : Matrix B A (ZMod 2)` and `H' : Matrix B' A' (ZMod 2)`. -/
def hgpHZ [DecidableEq B] [DecidableEq A']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2)) :
    Matrix (B × A') ((A × A') ⊕ (B × B')) (ZMod 2) :=
  Matrix.of fun
    | (b, a'), .inl (a, a'₁) => if a' = a'₁ then H b a else 0
    | (b, a'), .inr (b₁, b') => if b = b₁ then H' b' a' else 0

/-- Definitional expansion of `QuantumCoding.CSSCode.hgpHZ`. -/
theorem hgpHZ_def [DecidableEq B] [DecidableEq A']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2)) :
    hgpHZ H H' =
      Matrix.of fun
        | (b, a'), .inl (a, a'₁) => if a' = a'₁ then H b a else 0
        | (b, a'), .inr (b₁, b') => if b = b₁ then H' b' a' else 0 :=
  rfl

/-- Evaluation of `hgpHZ H H'` on left-sector qubits `.inl (a, a'₁)`. -/
@[simp, grind =]
theorem hgpHZ_apply_inl [DecidableEq B] [DecidableEq A']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (b : B) (a' : A') (a : A) (a'₁ : A') :
    hgpHZ H H' (b, a') (.inl (a, a'₁)) = if a' = a'₁ then H b a else 0 :=
  rfl

/-- Evaluation of `hgpHZ H H'` on right-sector qubits `.inr (b₁, b')`. -/
@[simp, grind =]
theorem hgpHZ_apply_inr [DecidableEq B] [DecidableEq A']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (b : B) (a' : A') (b₁ : B) (b' : B') :
    hgpHZ H H' (b, a') (.inr (b₁, b')) = if b = b₁ then H' b' a' else 0 :=
  rfl

/-- Diagonal evaluation of `hgpHZ H H'` at `.inl (a, a')`. -/
theorem hgpHZ_apply_inl_self [DecidableEq B] [DecidableEq A']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (b : B) (a' : A') (a : A) :
    hgpHZ H H' (b, a') (.inl (a, a')) = H b a := by
  simp

/-- Diagonal evaluation of `hgpHZ H H'` at `.inr (b, b')`. -/
theorem hgpHZ_apply_inr_self [DecidableEq B] [DecidableEq A']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (b : B) (a' : A') (b' : B') :
    hgpHZ H H' (b, a') (.inr (b, b')) = H' b' a' := by
  simp

/-- The hypergraph product CSS code associated to two binary check matrices
`H : Matrix B A (ZMod 2)` and `H' : Matrix B' A' (ZMod 2)`. -/
def hgpCode [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2)) :
    CSSCode ((A × A') ⊕ (B × B')) (A × B') (B × A') where
  hX := hgpHX H H'
  hZ := hgpHZ H H'

/-- Definitional expansion of `QuantumCoding.CSSCode.hgpCode`. -/
theorem hgpCode_def [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2)) :
    hgpCode H H' = ⟨hgpHX H H', hgpHZ H H'⟩ :=
  rfl

/-- The `X`-check matrix of `hgpCode H H'` is `hgpHX H H'`. -/
@[simp]
theorem hgpCode_hX [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2)) :
    (hgpCode H H').hX = hgpHX H H' :=
  rfl

/-- The `Z`-check matrix of `hgpCode H H'` is `hgpHZ H H'`. -/
@[simp]
theorem hgpCode_hZ [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2)) :
    (hgpCode H H').hZ = hgpHZ H H' :=
  rfl

end HypergraphProductDef

/-! ### 2. Commutativity, Check Supports, Weights, and Degrees -/

section CommutativityAndSupports

variable {A B A' B' : Type*}

/-- Every hypergraph product CSS code satisfies the CSS commutativity condition
`hX * hZᵀ = 0` over `ZMod 2`. -/
theorem hgpCode_commutes [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2)) :
    (hgpCode H H').Commutes := by
  rw [commutes_iff_dotProduct]
  rintro ⟨a, b'⟩ ⟨b, a'⟩
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, hgpCode_hX, hgpCode_hZ,
    Matrix.row_apply, hgpHX_apply_inl, hgpHX_apply_inr, hgpHZ_apply_inl, hgpHZ_apply_inr]
  have hleft :
      (∑ a₁ : A, ∑ a'₁ : A',
        (if a = a₁ then H' b' a'₁ else 0) * (if a' = a'₁ then H b a₁ else 0)) =
        H' b' a' * H b a := by
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single a']
      · simp
      · intro a'₁ _ ha'₁
        simp [Ne.symm ha'₁]
      · intro ha'
        exact False.elim (ha' (Finset.mem_univ a'))
    · intro a₁ _ ha₁
      simp [Ne.symm ha₁]
    · intro ha
      exact False.elim (ha (Finset.mem_univ a))
  have hright :
      (∑ b₁ : B, ∑ b'₁ : B',
        (if b' = b'₁ then H b₁ a else 0) * (if b = b₁ then H' b'₁ a' else 0)) =
        H b a * H' b' a' := by
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single b']
      · simp
      · intro b'₁ _ hb'₁
        simp [Ne.symm hb'₁]
      · intro hb'
        exact False.elim (hb' (Finset.mem_univ b'))
    · intro b₁ _ hb₁
      simp [Ne.symm hb₁]
    · intro hb
      exact False.elim (hb (Finset.mem_univ b))
  rw [hleft, hright, mul_comm (H b a) (H' b' a')]
  generalize H' b' a' * H b a = x
  fin_cases x <;> decide

/-- Left-sector membership in `(hgpCode H H').xSupport (a, b')`. -/
@[grind =]
theorem mem_hgpCode_xSupport_inl [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (a : A) (b' : B') (a₁ : A) (a' : A') :
    Sum.inl (a₁, a') ∈ (hgpCode H H').xSupport (a, b') ↔ a = a₁ ∧ H' b' a' ≠ 0 := by
  simp only [mem_xSupport_iff, hgpCode_hX, hgpHX_apply_inl, ne_eq, ite_eq_right_iff, not_forall]
  tauto

/-- Right-sector membership in `(hgpCode H H').xSupport (a, b')`. -/
@[grind =]
theorem mem_hgpCode_xSupport_inr [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (a : A) (b' : B') (b : B) (b'₁ : B') :
    Sum.inr (b, b'₁) ∈ (hgpCode H H').xSupport (a, b') ↔ b' = b'₁ ∧ H b a ≠ 0 := by
  simp only [mem_xSupport_iff, hgpCode_hX, hgpHX_apply_inr, ne_eq, ite_eq_right_iff, not_forall]
  tauto

/-- Left-sector membership in `(hgpCode H H').zSupport (b, a')`. -/
@[grind =]
theorem mem_hgpCode_zSupport_inl [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (b : B) (a' : A') (a : A) (a'₁ : A') :
    Sum.inl (a, a'₁) ∈ (hgpCode H H').zSupport (b, a') ↔ a' = a'₁ ∧ H b a ≠ 0 := by
  simp only [mem_zSupport_iff, hgpCode_hZ, hgpHZ_apply_inl, ne_eq, ite_eq_right_iff, not_forall]
  tauto

/-- Right-sector membership in `(hgpCode H H').zSupport (b, a')`. -/
@[grind =]
theorem mem_hgpCode_zSupport_inr [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (b : B) (a' : A') (b₁ : B) (b' : B') :
    Sum.inr (b₁, b') ∈ (hgpCode H H').zSupport (b, a') ↔ b = b₁ ∧ H' b' a' ≠ 0 := by
  simp only [mem_zSupport_iff, hgpCode_hZ, hgpHZ_apply_inr, ne_eq, ite_eq_right_iff, not_forall]
  tauto

/-- Disjoint-sum characterization of the `X`-check support `(hgpCode H H').xSupport (a, b')`. -/
theorem hgpCode_xSupport [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2)) (a : A) (b' : B') :
    (hgpCode H H').xSupport (a, b') =
      (({a} : Finset A) ×ˢ support (H'.row b')).disjSum
        (support (H.col a) ×ˢ ({b'} : Finset B')) := by
  ext (⟨a₁, a'⟩ | ⟨b, b'₁⟩) <;> simp [and_comm]

/-- Disjoint-sum characterization of the `Z`-check support `(hgpCode H H').zSupport (b, a')`. -/
theorem hgpCode_zSupport [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2)) (b : B) (a' : A') :
    (hgpCode H H').zSupport (b, a') =
      (support (H.row b) ×ˢ ({a'} : Finset A')).disjSum
        (({b} : Finset B) ×ˢ support (H'.col a')) := by
  ext (⟨a, a'₁⟩ | ⟨b₁, b'⟩) <;> simp [and_comm]

/-- Incident `X`-checks of a left-sector qubit `.inl (a, a')`. -/
theorem hgpCode_xChecksOf_inl [Fintype A] [Fintype B']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2)) (a : A) (a' : A') :
    (hgpCode H H').xChecksOf (.inl (a, a')) =
      ({a} : Finset A) ×ˢ support (H'.col a') := by
  ext ⟨a₁, b'⟩
  simp [eq_comm, and_comm]

/-- Incident `X`-checks of a right-sector qubit `.inr (b, b')`. -/
theorem hgpCode_xChecksOf_inr [Fintype A] [Fintype B']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2)) (b : B) (b' : B') :
    (hgpCode H H').xChecksOf (.inr (b, b')) =
      support (H.row b) ×ˢ ({b'} : Finset B') := by
  ext ⟨a, b'₁⟩
  simp [eq_comm, and_comm]

/-- Incident `Z`-checks of a left-sector qubit `.inl (a, a')`. -/
theorem hgpCode_zChecksOf_inl [Fintype B] [Fintype A']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2)) (a : A) (a' : A') :
    (hgpCode H H').zChecksOf (.inl (a, a')) =
      support (H.col a) ×ˢ ({a'} : Finset A') := by
  ext ⟨b, a'₁⟩
  simp [eq_comm, and_comm]

/-- Incident `Z`-checks of a right-sector qubit `.inr (b, b')`. -/
theorem hgpCode_zChecksOf_inr [Fintype B] [Fintype A']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2)) (b : B) (b' : B') :
    (hgpCode H H').zChecksOf (.inr (b, b')) =
      ({b} : Finset B) ×ˢ support (H'.row b') := by
  ext ⟨b₁, a'⟩
  simp [eq_comm, and_comm]

/-- Weight of `X`-check `(a, b')` in `hgpCode H H'`. -/
theorem hgpCode_xCheckWeight [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2)) (a : A) (b' : B') :
    (hgpCode H H').xCheckWeight (a, b') =
      hammingNorm (H'.row b') + hammingNorm (H.col a) := by
  rw [xCheckWeight_def, hgpCode_xSupport, Finset.card_disjSum, Finset.card_product,
    Finset.card_product, Finset.card_singleton, Finset.card_singleton, one_mul, mul_one,
    card_support_eq_hammingNorm, card_support_eq_hammingNorm]

/-- Weight of `Z`-check `(b, a')` in `hgpCode H H'`. -/
theorem hgpCode_zCheckWeight [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2)) (b : B) (a' : A') :
    (hgpCode H H').zCheckWeight (b, a') =
      hammingNorm (H.row b) + hammingNorm (H'.col a') := by
  rw [zCheckWeight_def, hgpCode_zSupport, Finset.card_disjSum, Finset.card_product,
    Finset.card_product, Finset.card_singleton, Finset.card_singleton, mul_one, one_mul,
    card_support_eq_hammingNorm, card_support_eq_hammingNorm]

/-- `X`-check degree of a left-sector qubit `.inl (a, a')`. -/
theorem hgpCode_xCheckDegree_inl [Fintype A] [Fintype B']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2)) (a : A) (a' : A') :
    (hgpCode H H').xCheckDegree (.inl (a, a')) = hammingNorm (H'.col a') := by
  rw [xCheckDegree_def, hgpCode_xChecksOf_inl, Finset.card_product, Finset.card_singleton,
    one_mul, card_support_eq_hammingNorm]

/-- `X`-check degree of a right-sector qubit `.inr (b, b')`. -/
theorem hgpCode_xCheckDegree_inr [Fintype A] [Fintype B']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2)) (b : B) (b' : B') :
    (hgpCode H H').xCheckDegree (.inr (b, b')) = hammingNorm (H.row b) := by
  rw [xCheckDegree_def, hgpCode_xChecksOf_inr, Finset.card_product, Finset.card_singleton,
    mul_one, card_support_eq_hammingNorm]

/-- `Z`-check degree of a left-sector qubit `.inl (a, a')`. -/
theorem hgpCode_zCheckDegree_inl [Fintype B] [Fintype A']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2)) (a : A) (a' : A') :
    (hgpCode H H').zCheckDegree (.inl (a, a')) = hammingNorm (H.col a) := by
  rw [zCheckDegree_def, hgpCode_zChecksOf_inl, Finset.card_product, Finset.card_singleton,
    mul_one, card_support_eq_hammingNorm]

/-- `Z`-check degree of a right-sector qubit `.inr (b, b')`. -/
theorem hgpCode_zCheckDegree_inr [Fintype B] [Fintype A']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2)) (b : B) (b' : B') :
    (hgpCode H H').zCheckDegree (.inr (b, b')) = hammingNorm (H'.row b') := by
  rw [zCheckDegree_def, hgpCode_zChecksOf_inr, Finset.card_product, Finset.card_singleton,
    one_mul, card_support_eq_hammingNorm]

/-- Constant `X`-check weight `d'_c + d_v` when `H` has column weight `d_v` and `H'` has row
weight `d'_c`. -/
theorem hgpCode_xCheckWeight_of_biregular [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    {H : Matrix B A (ZMod 2)} {H' : Matrix B' A' (ZMod 2)} {dv dc' : ℕ}
    (hH : ∀ a, hammingNorm (H.col a) = dv) (hH' : ∀ b', hammingNorm (H'.row b') = dc')
    (a : A) (b' : B') :
    (hgpCode H H').xCheckWeight (a, b') = dc' + dv := by
  rw [hgpCode_xCheckWeight, hH', hH]

/-- Constant `Z`-check weight `d_c + d'_v` when `H` has row weight `d_c` and `H'` has column
weight `d'_v`. -/
theorem hgpCode_zCheckWeight_of_biregular [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    {H : Matrix B A (ZMod 2)} {H' : Matrix B' A' (ZMod 2)} {dc dv' : ℕ}
    (hH : ∀ b, hammingNorm (H.row b) = dc) (hH' : ∀ a', hammingNorm (H'.col a') = dv')
    (b : B) (a' : A') :
    (hgpCode H H').zCheckWeight (b, a') = dc + dv' := by
  rw [hgpCode_zCheckWeight, hH, hH']

end CommutativityAndSupports

/-! ### 3. Repetition Parity-Check Matrix and Planar Surface Code -/

section RepetitionAndSurface

/-- The `n × (n + 1)` binary parity-check matrix of the length-`(n + 1)` classical repetition
code, with row `r` supported on `{r, r + 1}`. -/
def repetitionParityCheck (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) (ZMod 2) :=
  Matrix.of fun r c ↦ if c.val = r.val ∨ c.val = r.val + 1 then 1 else 0

/-- Definitional expansion of `QuantumCoding.CSSCode.repetitionParityCheck`. -/
theorem repetitionParityCheck_def (n : ℕ) :
    repetitionParityCheck n =
      Matrix.of fun r c ↦ if c.val = r.val ∨ c.val = r.val + 1 then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `QuantumCoding.CSSCode.repetitionParityCheck`. -/
@[simp, grind =]
theorem repetitionParityCheck_apply (n : ℕ) (r : Fin n) (c : Fin (n + 1)) :
    repetitionParityCheck n r c = if c.val = r.val ∨ c.val = r.val + 1 then 1 else 0 :=
  rfl

private lemma fin_castSucc_ne_succ {n : ℕ} (r : Fin n) : r.castSucc ≠ r.succ := by
  intro h
  have hv : r.castSucc.val = r.succ.val := congrArg Fin.val h
  simp only [Fin.val_castSucc, Fin.val_succ] at hv
  omega

/-- Row `r` of `repetitionParityCheck n` is supported on `{r.castSucc, r.succ}`. -/
theorem support_repetitionParityCheck_row (n : ℕ) (r : Fin n) :
    support ((repetitionParityCheck n).row r) = {r.castSucc, r.succ} := by
  ext c
  simp only [mem_support_iff, Matrix.row_apply, repetitionParityCheck_apply, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, ne_eq, ite_eq_right_iff,
    one_ne_zero, imp_false, not_not]

/-- Every row of `repetitionParityCheck n` has Hamming weight `2`. -/
theorem hammingNorm_repetitionParityCheck_row (n : ℕ) (r : Fin n) :
    hammingNorm ((repetitionParityCheck n).row r) = 2 := by
  rw [← card_support_eq_hammingNorm, support_repetitionParityCheck_row,
    Finset.card_pair (fin_castSucc_ne_succ r)]

/-- The `n × (n + 1)` repetition parity-check matrix has full row rank `n`. -/
theorem repetitionParityCheck_rank (n : ℕ) :
    (repetitionParityCheck n).rank = n := by
  let R : Matrix (Fin (n + 1)) (Fin n) (ZMod 2) :=
    Matrix.of fun c r ↦ if c.val ≤ r.val then 1 else 0
  have hmul : repetitionParityCheck n * R = 1 := by
    ext r₁ r₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum :
        (∑ c : Fin (n + 1), repetitionParityCheck n r₁ c * R c r₂) =
          R r₁.castSucc r₂ + R r₁.succ r₂ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₁.castSucc)]
      have hmem : r₁.succ ∈ Finset.univ.erase r₁.castSucc :=
        Finset.mem_erase.mpr ⟨(fin_castSucc_ne_succ r₁).symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      have hzero :
          ∑ c ∈ (Finset.univ.erase r₁.castSucc).erase r₁.succ,
            repetitionParityCheck n r₁ c * R c r₂ = 0 := by
        refine Finset.sum_eq_zero fun c hc ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hc
        obtain ⟨hc2, hc1, _⟩ := hc
        have hne1 : c.val ≠ r₁.val := fun h ↦ hc1 (Fin.ext h)
        have hne2 : c.val ≠ r₁.val + 1 := fun h ↦ hc2 (Fin.ext h)
        simp [repetitionParityCheck_apply, hne1, hne2]
      rw [hzero, add_zero, repetitionParityCheck_apply, repetitionParityCheck_apply]
      simp
    rw [hsum]
    simp only [R, Matrix.of_apply, Fin.val_castSucc, Fin.val_succ]
    by_cases hlt : r₁.val < r₂.val
    · have h1 : r₁.val ≤ r₂.val := Nat.le_of_lt hlt
      have h2 : r₁.val + 1 ≤ r₂.val := hlt
      have hne : r₁ ≠ r₂ := fun h ↦ Nat.lt_irrefl _ (h ▸ hlt)
      simp only [h1, h2, hne, ↓reduceIte]
      decide
    · by_cases heq : r₁ = r₂
      · subst heq
        simp
      · have hgt : r₂.val < r₁.val := by
          have : r₁.val ≠ r₂.val := fun h ↦ heq (Fin.ext h)
          omega
        have h1 : ¬ r₁.val ≤ r₂.val := by omega
        have h2 : ¬ r₁.val + 1 ≤ r₂.val := by omega
        simp [h1, h2, heq]
  have hle1 : n ≤ (repetitionParityCheck n).rank := by
    calc n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
      _ = (1 : Matrix (Fin n) (Fin n) (ZMod 2)).rank := Matrix.rank_one.symm
      _ = (repetitionParityCheck n * R).rank := by rw [hmul]
      _ ≤ (repetitionParityCheck n).rank := Matrix.rank_mul_le_left _ _
  have hle2 : (repetitionParityCheck n).rank ≤ n := by
    simpa using Matrix.rank_le_card_height (repetitionParityCheck n)
  exact le_antisymm hle2 hle1

/-- The `(m, n)` planar surface code obtained as the hypergraph product of the `m × (m + 1)` and
`n × (n + 1)` repetition parity-check matrices. -/
def surfaceCode (m n : ℕ) :
    CSSCode ((Fin (m + 1) × Fin (n + 1)) ⊕ (Fin m × Fin n))
      (Fin (m + 1) × Fin n) (Fin m × Fin (n + 1)) :=
  hgpCode (repetitionParityCheck m) (repetitionParityCheck n)

/-- Definitional expansion of `QuantumCoding.CSSCode.surfaceCode`. -/
theorem surfaceCode_def (m n : ℕ) :
    surfaceCode m n = hgpCode (repetitionParityCheck m) (repetitionParityCheck n) :=
  rfl

/-- Every planar surface code satisfies the CSS commutativity condition. -/
theorem surfaceCode_commutes (m n : ℕ) : (surfaceCode m n).Commutes :=
  hgpCode_commutes (repetitionParityCheck m) (repetitionParityCheck n)

/-- Number of physical qubits `(m + 1)(n + 1) + mn` of `surfaceCode m n`. -/
private lemma surfaceCode_card_qubits (m n : ℕ) :
    Fintype.card ((Fin (m + 1) × Fin (n + 1)) ⊕ (Fin m × Fin n)) =
      (m + 1) * (n + 1) + m * n := by
  simp

end RepetitionAndSurface

/-! ### 4. Rank and Logical Dimension Bounds for Hypergraph Product Codes -/

section DimensionBounds

variable {A B A' B' : Type*}

/-- Physical qubit count of `hgpCode H H'`. -/
private lemma hgpCode_card_qubits [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] :
    Fintype.card ((A × A') ⊕ (B × B')) =
      Fintype.card A * Fintype.card A' + Fintype.card B * Fintype.card B' := by
  simp

/-- Upper bound on the rank of `(hgpCode H H').hX`. -/
theorem hgpCode_rank_hX_le [Fintype A] [Fintype B']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2)) :
    (hgpCode H H').hX.rank ≤ Fintype.card A * Fintype.card B' := by
  simpa using Matrix.rank_le_card_height (hgpCode H H').hX

/-- Upper bound on the rank of `(hgpCode H H').hZ`. -/
theorem hgpCode_rank_hZ_le [Fintype B] [Fintype A']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2)) :
    (hgpCode H H').hZ.rank ≤ Fintype.card B * Fintype.card A' := by
  simpa using Matrix.rank_le_card_height (hgpCode H H').hZ

/-- General lower bound on the logical dimension of `hgpCode H H'`. -/
theorem hgpCode_logicalDim_ge [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2)) :
    Fintype.card A * Fintype.card A' + Fintype.card B * Fintype.card B' -
      Fintype.card A * Fintype.card B' - Fintype.card B * Fintype.card A' ≤
      (hgpCode H H').logicalDim := by
  rw [logicalDim_def, hgpCode_card_qubits]
  have hX := hgpCode_rank_hX_le H H'
  have hZ := hgpCode_rank_hZ_le H H'
  omega

/-- Factored lower bound `(|A| - |B|)(|A'| - |B'|) ≤ logicalDim` when `|B| ≤ |A|` and
`|B'| ≤ |A'|`. -/
theorem hgpCode_logicalDim_ge_mul [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (hBA : Fintype.card B ≤ Fintype.card A) (hB'A' : Fintype.card B' ≤ Fintype.card A') :
    (Fintype.card A - Fintype.card B) * (Fintype.card A' - Fintype.card B') ≤
      (hgpCode H H').logicalDim := by
  have hge := hgpCode_logicalDim_ge H H'
  have hsum :
      (Fintype.card A - Fintype.card B) * (Fintype.card A' - Fintype.card B') +
        Fintype.card A * Fintype.card B' + Fintype.card B * Fintype.card A' =
        Fintype.card A * Fintype.card A' + Fintype.card B * Fintype.card B' := by
    zify [hBA, hB'A']
    ring
  omega

/-- Every planar surface code encodes at least `1` logical qubit. -/
theorem surfaceCode_one_le_logicalDim (m n : ℕ) :
    1 ≤ (surfaceCode m n).logicalDim := by
  rw [surfaceCode_def]
  have hge := hgpCode_logicalDim_ge_mul (repetitionParityCheck m) (repetitionParityCheck n)
    (by simp) (by simp)
  simpa using hge

/-- Physical qubit count `|A|^2 + |B|^2` of a symmetric hypergraph product code `hgpCode H H`. -/
private lemma hgpCode_self_card_qubits [Fintype A] [Fintype B] :
    Fintype.card ((A × A) ⊕ (B × B)) = Fintype.card A ^ 2 + Fintype.card B ^ 2 := by
  simp [sq]

/-- Lower bound `(|A| - |B|)^2 ≤ (hgpCode H H).logicalDim` when `|B| ≤ |A|`. -/
theorem hgpCode_self_logicalDim_ge [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (H : Matrix B A (ZMod 2)) (hBA : Fintype.card B ≤ Fintype.card A) :
    (Fintype.card A - Fintype.card B) ^ 2 ≤ (hgpCode H H).logicalDim := by
  simpa [sq] using hgpCode_logicalDim_ge_mul H H hBA hBA

/-- Physical qubit count `25 * s ^ 2` of a symmetric `4s × 3s` hypergraph product code. -/
private lemma hgpCode_biregular34_card_qubits [Fintype A] [Fintype B] {s : ℕ}
    (hA : Fintype.card A = 4 * s) (hB : Fintype.card B = 3 * s) :
    Fintype.card ((A × A) ⊕ (B × B)) = 25 * s ^ 2 := by
  rw [hgpCode_self_card_qubits, hA, hB]
  ring

/-- Logical dimension lower bound `s ^ 2 ≤ (hgpCode H H).logicalDim` for a symmetric `4s × 3s`
hypergraph product code. -/
theorem hgpCode_biregular34_logicalDim_ge [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (H : Matrix B A (ZMod 2)) {s : ℕ}
    (hA : Fintype.card A = 4 * s) (hB : Fintype.card B = 3 * s) :
    s ^ 2 ≤ (hgpCode H H).logicalDim := by
  have hle : Fintype.card B ≤ Fintype.card A := by omega
  have hge := hgpCode_self_logicalDim_ge H hle
  rw [hA, hB] at hge
  have hs : (4 * s - 3 * s) ^ 2 = s ^ 2 := by
    have : 4 * s - 3 * s = s := by omega
    rw [this]
  rw [hs] at hge
  exact hge

end DimensionBounds

/-! ### 5. Cycle-Intersection Lemmas in the Hypergraph Product `Z`-Tanner Graph -/

section CycleIntersections

variable {A B A' B' : Type*}

/-- Exact intersection of two `Z`-check supports in `hgpCode H H'`. -/
theorem hgpCode_zSupport_inter_eq [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2)) (u v : B) (u' v' : A') :
    (hgpCode H H').zSupport (u, u') ∩ (hgpCode H H').zSupport (v, v') =
      ((support (H.row u) ∩ support (H.row v)) ×ˢ
        (({u'} : Finset A') ∩ {v'})).disjSum
        ((({u} : Finset B) ∩ {v}) ×ˢ
          (support (H'.col u') ∩ support (H'.col v'))) := by
  ext (⟨a, a'₁⟩ | ⟨b₁, b'⟩) <;> simp <;> tauto

/-- Intersection of two `Z`-check supports sharing the same `A'`-coordinate `a'` with `u ≠ v`. -/
theorem hgpCode_zSupport_inter_same_snd_of_ne [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2)) {u v : B} (huv : u ≠ v) (a' : A') :
    (hgpCode H H').zSupport (u, a') ∩ (hgpCode H H').zSupport (v, a') =
      ((support (H.row u) ∩ support (H.row v)) ×ˢ ({a'} : Finset A')).map
        Function.Embedding.inl := by
  ext (⟨a, a'₁⟩ | ⟨b₁, b'⟩)
  · simp only [Finset.mem_inter, mem_hgpCode_zSupport_inl, Finset.mem_map, Finset.mem_product,
      Finset.mem_singleton, mem_support_iff, Matrix.row_apply, Function.Embedding.inl_apply,
      Sum.inl.injEq, exists_eq_right]
    tauto
  · simp only [Finset.mem_inter, mem_hgpCode_zSupport_inr, Finset.mem_map, Finset.mem_product,
      Finset.mem_singleton, Function.Embedding.inl_apply, reduceCtorEq, and_false, exists_false,
      iff_false, not_and]
    rintro ⟨rfl, _⟩ h2 _
    exact huv h2.symm

/-- Intersection of two `Z`-check supports sharing the same `B`-coordinate `b` with `u' ≠ v'`. -/
theorem hgpCode_zSupport_inter_same_fst_of_ne [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2)) (b : B) {u' v' : A'} (huv' : u' ≠ v') :
    (hgpCode H H').zSupport (b, u') ∩ (hgpCode H H').zSupport (b, v') =
      (({b} : Finset B) ×ˢ (support (H'.col u') ∩ support (H'.col v'))).map
        Function.Embedding.inr := by
  ext (⟨a, a'₁⟩ | ⟨b₁, b'⟩)
  · simp only [Finset.mem_inter, mem_hgpCode_zSupport_inl, Finset.mem_map, Finset.mem_product,
      Finset.mem_singleton, Function.Embedding.inr_apply, reduceCtorEq, and_false, exists_false,
      iff_false, not_and]
    rintro ⟨rfl, _⟩ h2 _
    exact huv' h2.symm
  · simp only [Finset.mem_inter, mem_hgpCode_zSupport_inr, Finset.mem_map, Finset.mem_product,
      Finset.mem_singleton, mem_support_iff, Matrix.col_apply, Function.Embedding.inr_apply,
      Sum.inr.injEq, exists_eq_right]
    tauto

/-- Two `Z`-checks `(u, u')` and `(v, v')` with both `u ≠ v` and `u' ≠ v'` have disjoint
supports. -/
theorem hgpCode_zSupport_disjoint_of_ne_of_ne [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    {u v : B} (huv : u ≠ v) {u' v' : A'} (huv' : u' ≠ v') :
    Disjoint ((hgpCode H H').zSupport (u, u')) ((hgpCode H H').zSupport (v, v')) := by
  rw [Finset.disjoint_left]
  rintro (⟨a, a'₁⟩ | ⟨b₁, b'⟩) h1 h2
  · simp only [mem_hgpCode_zSupport_inl] at h1 h2
    exact huv' (h1.1.trans h2.1.symm)
  · simp only [mem_hgpCode_zSupport_inr] at h1 h2
    exact huv (h1.1.trans h2.1.symm)

/-- Two `Z`-checks `(b, a'₁)` and `(b, a'₂)` have disjoint supports when columns `a'₁` and `a'₂`
of `H'` have disjoint supports. -/
theorem hgpCode_zSupport_disjoint_of_disjoint_col [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (b : B) {a'₁ a'₂ : A'} (hne : a'₁ ≠ a'₂)
    (hcol : Disjoint (support (H'.col a'₁)) (support (H'.col a'₂))) :
    Disjoint ((hgpCode H H').zSupport (b, a'₁)) ((hgpCode H H').zSupport (b, a'₂)) := by
  rw [Finset.disjoint_iff_inter_eq_empty, hgpCode_zSupport_inter_same_fst_of_ne H H' b hne,
    Finset.disjoint_iff_inter_eq_empty.mp hcol, Finset.product_empty, Finset.map_empty]

/-- No `X`-check `(a, b')` contains two distinct left-sector qubits `.inl (a₁, a')` and
`.inl (a₂, a')` with `a₁ ≠ a₂`. -/
theorem not_both_inl_mem_hgpCode_xSupport_of_ne [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    {a₁ a₂ : A} (hne : a₁ ≠ a₂) (a' : A') (a : A) (b' : B') :
    ¬ (Sum.inl (a₁, a') ∈ (hgpCode H H').xSupport (a, b') ∧
       Sum.inl (a₂, a') ∈ (hgpCode H H').xSupport (a, b')) := by
  rintro ⟨h1, h2⟩
  simp only [mem_hgpCode_xSupport_inl] at h1 h2
  exact hne (h1.1.symm.trans h2.1)

/-- Even check weight of `(b, a')` when `H.row b` and `H'.col a'` both have even weight. -/
theorem hgpCode_zCheckWeight_even_of_even [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2)) (b : B) (a' : A')
    (hb : Even (hammingNorm (H.row b))) (ha' : Even (hammingNorm (H'.col a'))) :
    Even ((hgpCode H H').zCheckWeight (b, a')) := by
  rw [hgpCode_zCheckWeight]
  exact hb.add ha'

/-- Adding two `Z`-check rows `(b, a'₁)` and `(b, a'₂)` produces a vector of even Hamming weight
whenever `hammingNorm (H'.col a'₁) + hammingNorm (H'.col a'₂)` is even (in particular, whenever
both columns have odd weight). -/
theorem hgpCode_card_support_add_zRow_even [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (b : B) (a'₁ a'₂ : A')
    (heven : Even (hammingNorm (H'.col a'₁) + hammingNorm (H'.col a'₂))) :
    Even (hammingNorm ((hgpCode H H').hZ.row (b, a'₁) + (hgpCode H H').hZ.row (b, a'₂))) := by
  rw [← card_support_eq_hammingNorm, support_add_eq_symmDiff]
  let S := (hgpCode H H').zSupport (b, a'₁)
  let T := (hgpCode H H').zSupport (b, a'₂)
  change Even (symmDiff S T).card
  have hsd : symmDiff S T = (S ∪ T) \ (S ∩ T) := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    tauto
  have h1 : (symmDiff S T).card + (S ∩ T).card = (S ∪ T).card := by
    rw [hsd, Finset.card_sdiff_add_card_eq_card Finset.inter_subset_union]
  have h2 : (S ∪ T).card + (S ∩ T).card = S.card + T.card :=
    Finset.card_union_add_card_inter S T
  have hS : S.card = hammingNorm (H.row b) + hammingNorm (H'.col a'₁) :=
    hgpCode_zCheckWeight H H' b a'₁
  have hT : T.card = hammingNorm (H.row b) + hammingNorm (H'.col a'₂) :=
    hgpCode_zCheckWeight H H' b a'₂
  obtain ⟨k, hk⟩ := heven
  refine ⟨hammingNorm (H.row b) + k - (S ∩ T).card, ?_⟩
  omega

/-- **Short-cycle lift (adjacent intersection)**: lifting a cycle of checks `b : ZMod r → B` along
`a' : A'` preserves singleton intersections
`support (H.row (b k)) ∩ support (H.row (b (k + 1))) = {a k}`. -/
theorem hgpCode_shortCycle_lift_inter_adj [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    {r : ℕ} {b : ZMod r → B} {a : ZMod r → A}
    (hb : Function.Injective b) (k : ZMod r) (hk : k ≠ k + 1)
    (hadj : support (H.row (b k)) ∩ support (H.row (b (k + 1))) = {a k}) (a' : A') :
    (hgpCode H H').zSupport (b k, a') ∩ (hgpCode H H').zSupport (b (k + 1), a') =
      {.inl (a k, a')} := by
  simp [hgpCode_zSupport_inter_same_snd_of_ne H H' (hb.ne hk) a', hadj]

/-- **Short-cycle lift (non-adjacent disjointness)**: if `support (H.row (b j))` and
`support (H.row (b k))` are disjoint for `j ≠ k`, then `(hgpCode H H').zSupport (b j, a')` and
`(hgpCode H H').zSupport (b k, a')` are disjoint. -/
theorem hgpCode_shortCycle_lift_disjoint [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    {r : ℕ} {b : ZMod r → B}
    (hb : Function.Injective b) {j k : ZMod r} (hjk : j ≠ k)
    (hdisj : support (H.row (b j)) ∩ support (H.row (b k)) = ∅) (a' : A') :
    Disjoint ((hgpCode H H').zSupport (b j, a')) ((hgpCode H H').zSupport (b k, a')) := by
  rw [Finset.disjoint_iff_inter_eq_empty,
    hgpCode_zSupport_inter_same_snd_of_ne H H' (hb.ne hjk) a', hdisj, Finset.empty_product,
    Finset.map_empty]

/-- **Short-cycle lift (`r = 2` double intersection)**: lifting a 2-cycle of checks `b 0, b 1`
sharing `{a 0, a 1}` along `a'` produces two `Z`-checks whose supports intersect in
`{.inl (a 0, a'), .inl (a 1, a')}`. -/
theorem hgpCode_shortCycle_lift_inter_two [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    {b : ZMod 2 → B} {a : ZMod 2 → A} (hb : b 0 ≠ b 1)
    (hinter : support (H.row (b 0)) ∩ support (H.row (b 1)) = {a 0, a 1}) (a' : A') :
    (hgpCode H H').zSupport (b 0, a') ∩ (hgpCode H H').zSupport (b 1, a') =
      {.inl (a 0, a'), .inl (a 1, a')} := by
  rw [hgpCode_zSupport_inter_same_snd_of_ne H H' hb a', hinter]
  ext (⟨x, y⟩ | ⟨u, v⟩) <;> simp

/-- **Short-cycle lift (`X`-check non-containment)**: if `a 0 ≠ a 1`, no `X`-check `(a_X, b'_X)`
contains all lifted intersection qubits `{.inl (a k, a') | k : ZMod r}`. -/
theorem hgpCode_shortCycle_lift_not_subset_xSupport
    [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    {r : ℕ} [NeZero r] {a : ZMod r → A} (ha : a 0 ≠ a 1) (a' : A') (a_X : A) (b'_X : B') :
    ¬ (Finset.univ.image (fun k : ZMod r ↦ (Sum.inl (a k, a') : (A × A') ⊕ (B × B'))) ⊆
        (hgpCode H H').xSupport (a_X, b'_X)) := by
  intro hsub
  have h0 : Sum.inl (a 0, a') ∈ (hgpCode H H').xSupport (a_X, b'_X) :=
    hsub (Finset.mem_image_of_mem _ (Finset.mem_univ 0))
  have h1 : Sum.inl (a 1, a') ∈ (hgpCode H H').xSupport (a_X, b'_X) :=
    hsub (Finset.mem_image_of_mem _ (Finset.mem_univ 1))
  exact not_both_inl_mem_hgpCode_xSupport_of_ne H H' ha a' a_X b'_X ⟨h0, h1⟩

/-- The 8 `Z`-checks `(b₁,a'₁), (b₂,a'₁), (b₃,a'₁), (b₃,a'₂), (b₃,a'₃), (b₂,a'₃), (b₁,a'₃),
(b₁,a'₂)` forming an 8-cycle in the hypergraph product `Z`-Tanner graph. -/
def hgpEightCycleChecks (b₁ b₂ b₃ : B) (a'₁ a'₂ a'₃ : A') : ZMod 8 → B × A' :=
  fun k ↦ match k.val with
    | 0 => (b₁, a'₁)
    | 1 => (b₂, a'₁)
    | 2 => (b₃, a'₁)
    | 3 => (b₃, a'₂)
    | 4 => (b₃, a'₃)
    | 5 => (b₂, a'₃)
    | 6 => (b₁, a'₃)
    | _ => (b₁, a'₂)

/-- The 8 intersection qubits along the 8-cycle `hgpEightCycleChecks`. -/
def hgpEightCycleQubits (b₁ b₃ : B) (a₁ a₂ : A) (b'₁ b'₂ : B') (a'₁ a'₃ : A') :
    ZMod 8 → (A × A') ⊕ (B × B') :=
  fun k ↦ match k.val with
    | 0 => .inl (a₁, a'₁)
    | 1 => .inl (a₂, a'₁)
    | 2 => .inr (b₃, b'₁)
    | 3 => .inr (b₃, b'₂)
    | 4 => .inl (a₂, a'₃)
    | 5 => .inl (a₁, a'₃)
    | 6 => .inr (b₁, b'₂)
    | _ => .inr (b₁, b'₁)

private lemma ne_of_mem_of_inter_eq_empty {α : Type*} [DecidableEq α] {S T : Finset α}
    {x : α} (hx : x ∈ S) (hdisj : S ∩ T = ∅) : S ≠ T := by
  intro hEq
  subst hEq
  rw [Finset.inter_self] at hdisj
  rw [hdisj] at hx
  exact Finset.notMem_empty x hx

private lemma ne_of_mem_of_inter_eq_singleton {α : Type*} [DecidableEq α] {S T : Finset α}
    {x y : α} (hx : x ∈ S) (hxy : x ≠ y) (hinter : S ∩ T = {y}) : S ≠ T := by
  intro hEq
  subst hEq
  rw [Finset.inter_self] at hinter
  rw [hinter, Finset.mem_singleton] at hx
  exact hxy hx

private lemma hgpCode_zSupport_disjoint_of_check_ne
    [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    {u v : B} {u' v' : A'}
    (h1 : u ≠ v ∨ support (H'.col u') ∩ support (H'.col v') = ∅)
    (h2 : u' ≠ v' ∨ support (H.row u) ∩ support (H.row v) = ∅) :
    Disjoint ((hgpCode H H').zSupport (u, u')) ((hgpCode H H').zSupport (v, v')) := by
  rw [Finset.disjoint_left]
  rintro (⟨a, a'₁⟩ | ⟨b₁, b'⟩) ha1 ha2
  · simp only [mem_hgpCode_zSupport_inl] at ha1 ha2
    rcases h2 with hne | hempty
    · exact hne (ha1.1.trans ha2.1.symm)
    · have : a ∈ support (H.row u) ∩ support (H.row v) :=
        Finset.mem_inter.mpr ⟨mem_support_iff.mpr ha1.2, mem_support_iff.mpr ha2.2⟩
      rw [hempty] at this
      exact Finset.notMem_empty a this
  · simp only [mem_hgpCode_zSupport_inr] at ha1 ha2
    rcases h1 with hne | hempty
    · exact hne (ha1.1.trans ha2.1.symm)
    · have : b' ∈ support (H'.col u') ∩ support (H'.col v') :=
        Finset.mem_inter.mpr ⟨mem_support_iff.mpr ha1.2, mem_support_iff.mpr ha2.2⟩
      rw [hempty] at this
      exact Finset.notMem_empty b' this

/-- **8-cycle product construction (consecutive intersections)**: given length-4 simple paths
`b₁, a₁, b₂, a₂, b₃` in `H` and `a'₁, b'₁, a'₂, b'₂, a'₃` in `H'` with no 4- or 6-cycles between
their vertices, consecutive `Z`-checks in `hgpEightCycleChecks` intersect in the single qubit
`hgpEightCycleQubits k`. -/
theorem hgpEightCycle_zSupport_inter_adj [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    {b₁ b₂ b₃ : B} {a₁ a₂ : A} {a'₁ a'₂ a'₃ : A'} {b'₁ b'₂ : B'}
    (hb1 : H b₁ a₁ = 1) (hb2a1 : H b₂ a₁ = 1) (hb2a2 : H b₂ a₂ = 1) (hb3 : H b₃ a₂ = 1)
    (hrow12 : support (H.row b₁) ∩ support (H.row b₂) = {a₁})
    (hrow23 : support (H.row b₂) ∩ support (H.row b₃) = {a₂})
    (hrow13 : support (H.row b₁) ∩ support (H.row b₃) = ∅)
    (ha'1 : H' b'₁ a'₁ = 1) (ha'2b1 : H' b'₁ a'₂ = 1)
    (ha'2b2 : H' b'₂ a'₂ = 1) (ha'3 : H' b'₂ a'₃ = 1)
    (hcol12 : support (H'.col a'₁) ∩ support (H'.col a'₂) = {b'₁})
    (hcol23 : support (H'.col a'₂) ∩ support (H'.col a'₃) = {b'₂})
    (hcol13 : support (H'.col a'₁) ∩ support (H'.col a'₃) = ∅)
    (k : ZMod 8) :
    (hgpCode H H').zSupport (hgpEightCycleChecks b₁ b₂ b₃ a'₁ a'₂ a'₃ k) ∩
      (hgpCode H H').zSupport (hgpEightCycleChecks b₁ b₂ b₃ a'₁ a'₂ a'₃ (k + 1)) =
      {hgpEightCycleQubits b₁ b₃ a₁ a₂ b'₁ b'₂ a'₁ a'₃ k} := by
  have ha1_mem_b1 : a₁ ∈ support (H.row b₁) := by simp [hb1]
  have ha1_mem_b2 : a₁ ∈ support (H.row b₂) := by simp [hb2a1]
  have ha2_mem_b2 : a₂ ∈ support (H.row b₂) := by simp [hb2a2]
  have ha2_mem_b3 : a₂ ∈ support (H.row b₃) := by simp [hb3]
  have ha12 : a₁ ≠ a₂ := by
    intro hEq
    subst hEq
    have hmem : a₁ ∈ support (H.row b₁) ∩ support (H.row b₃) :=
      Finset.mem_inter.mpr ⟨ha1_mem_b1, ha2_mem_b3⟩
    rw [hrow13] at hmem
    exact Finset.notMem_empty a₁ hmem
  have hb12 : b₁ ≠ b₂ := fun h ↦
    ne_of_mem_of_inter_eq_singleton ha2_mem_b2 ha12.symm
      (by rw [Finset.inter_comm]; exact hrow12) (congrArg (fun b : B ↦ support (H.row b)) h.symm)
  have hb23 : b₂ ≠ b₃ := fun h ↦
    ne_of_mem_of_inter_eq_singleton ha1_mem_b2 ha12
      hrow23 (congrArg (fun b : B ↦ support (H.row b)) h)
  have hb'1_mem_a'1 : b'₁ ∈ support (H'.col a'₁) := by simp [ha'1]
  have hb'1_mem_a'2 : b'₁ ∈ support (H'.col a'₂) := by simp [ha'2b1]
  have hb'2_mem_a'2 : b'₂ ∈ support (H'.col a'₂) := by simp [ha'2b2]
  have hb'2_mem_a'3 : b'₂ ∈ support (H'.col a'₃) := by simp [ha'3]
  have hb'12 : b'₁ ≠ b'₂ := by
    intro hEq
    subst hEq
    have hmem : b'₁ ∈ support (H'.col a'₁) ∩ support (H'.col a'₃) :=
      Finset.mem_inter.mpr ⟨hb'1_mem_a'1, hb'2_mem_a'3⟩
    rw [hcol13] at hmem
    exact Finset.notMem_empty b'₁ hmem
  have ha'12 : a'₁ ≠ a'₂ := fun h ↦
    ne_of_mem_of_inter_eq_singleton hb'2_mem_a'2 hb'12.symm
      (by rw [Finset.inter_comm]; exact hcol12)
      (congrArg (fun a' : A' ↦ support (H'.col a')) h.symm)
  have ha'23 : a'₂ ≠ a'₃ := fun h ↦
    ne_of_mem_of_inter_eq_singleton hb'1_mem_a'2 hb'12
      hcol23 (congrArg (fun a' : A' ↦ support (H'.col a')) h)
  have hk8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
    fin_cases k <;> tauto
  rcases hk8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (hgpCode H H').zSupport (b₁, a'₁) ∩ (hgpCode H H').zSupport (b₂, a'₁) = {.inl (a₁, a'₁)}
    simp [hgpCode_zSupport_inter_same_snd_of_ne H H' hb12 a'₁, hrow12]
  · change (hgpCode H H').zSupport (b₂, a'₁) ∩ (hgpCode H H').zSupport (b₃, a'₁) = {.inl (a₂, a'₁)}
    simp [hgpCode_zSupport_inter_same_snd_of_ne H H' hb23 a'₁, hrow23]
  · change (hgpCode H H').zSupport (b₃, a'₁) ∩ (hgpCode H H').zSupport (b₃, a'₂) = {.inr (b₃, b'₁)}
    simp [hgpCode_zSupport_inter_same_fst_of_ne H H' b₃ ha'12, hcol12]
  · change (hgpCode H H').zSupport (b₃, a'₂) ∩ (hgpCode H H').zSupport (b₃, a'₃) = {.inr (b₃, b'₂)}
    simp [hgpCode_zSupport_inter_same_fst_of_ne H H' b₃ ha'23, hcol23]
  · change (hgpCode H H').zSupport (b₃, a'₃) ∩ (hgpCode H H').zSupport (b₂, a'₃) = {.inl (a₂, a'₃)}
    simp [hgpCode_zSupport_inter_same_snd_of_ne H H' hb23.symm a'₃, Finset.inter_comm, hrow23]
  · change (hgpCode H H').zSupport (b₂, a'₃) ∩ (hgpCode H H').zSupport (b₁, a'₃) = {.inl (a₁, a'₃)}
    simp [hgpCode_zSupport_inter_same_snd_of_ne H H' hb12.symm a'₃, Finset.inter_comm, hrow12]
  · change (hgpCode H H').zSupport (b₁, a'₃) ∩ (hgpCode H H').zSupport (b₁, a'₂) = {.inr (b₁, b'₂)}
    simp [hgpCode_zSupport_inter_same_fst_of_ne H H' b₁ ha'23.symm, Finset.inter_comm, hcol23]
  · change (hgpCode H H').zSupport (b₁, a'₂) ∩ (hgpCode H H').zSupport (b₁, a'₁) = {.inr (b₁, b'₁)}
    simp [hgpCode_zSupport_inter_same_fst_of_ne H H' b₁ ha'12.symm, Finset.inter_comm, hcol12]

/-- **8-cycle product construction (non-adjacent disjointness)**: any two `Z`-checks in
`hgpEightCycleChecks` at cyclic distance `≥ 2` have disjoint supports. -/
theorem hgpEightCycle_zSupport_disjoint [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    {b₁ b₂ b₃ : B} {a₁ a₂ : A} {a'₁ a'₂ a'₃ : A'} {b'₁ b'₂ : B'}
    (hb1 : H b₁ a₁ = 1) (hb2a1 : H b₂ a₁ = 1) (hb2a2 : H b₂ a₂ = 1) (hb3 : H b₃ a₂ = 1)
    (hrow12 : support (H.row b₁) ∩ support (H.row b₂) = {a₁})
    (hrow23 : support (H.row b₂) ∩ support (H.row b₃) = {a₂})
    (hrow13 : support (H.row b₁) ∩ support (H.row b₃) = ∅)
    (ha'1 : H' b'₁ a'₁ = 1) (ha'2b1 : H' b'₁ a'₂ = 1)
    (ha'2b2 : H' b'₂ a'₂ = 1) (ha'3 : H' b'₂ a'₃ = 1)
    (hcol12 : support (H'.col a'₁) ∩ support (H'.col a'₂) = {b'₁})
    (hcol23 : support (H'.col a'₂) ∩ support (H'.col a'₃) = {b'₂})
    (hcol13 : support (H'.col a'₁) ∩ support (H'.col a'₃) = ∅)
    {j k : ZMod 8} (hjk : k ≠ j) (hjk1 : k ≠ j + 1) (hkj1 : j ≠ k + 1) :
    Disjoint
      ((hgpCode H H').zSupport (hgpEightCycleChecks b₁ b₂ b₃ a'₁ a'₂ a'₃ j))
      ((hgpCode H H').zSupport (hgpEightCycleChecks b₁ b₂ b₃ a'₁ a'₂ a'₃ k)) := by
  have ha1_mem_b1 : a₁ ∈ support (H.row b₁) := by simp [hb1]
  have ha1_mem_b2 : a₁ ∈ support (H.row b₂) := by simp [hb2a1]
  have ha2_mem_b2 : a₂ ∈ support (H.row b₂) := by simp [hb2a2]
  have ha2_mem_b3 : a₂ ∈ support (H.row b₃) := by simp [hb3]
  have ha12 : a₁ ≠ a₂ := by
    intro hEq
    subst hEq
    have hmem : a₁ ∈ support (H.row b₁) ∩ support (H.row b₃) :=
      Finset.mem_inter.mpr ⟨ha1_mem_b1, ha2_mem_b3⟩
    rw [hrow13] at hmem
    exact Finset.notMem_empty a₁ hmem
  have hb12 : b₁ ≠ b₂ := fun h ↦
    ne_of_mem_of_inter_eq_singleton ha2_mem_b2 ha12.symm
      (by rw [Finset.inter_comm]; exact hrow12) (congrArg (fun b : B ↦ support (H.row b)) h.symm)
  have hb23 : b₂ ≠ b₃ := fun h ↦
    ne_of_mem_of_inter_eq_singleton ha1_mem_b2 ha12
      hrow23 (congrArg (fun b : B ↦ support (H.row b)) h)
  have hb13 : b₁ ≠ b₃ := fun h ↦
    ne_of_mem_of_inter_eq_empty ha1_mem_b1 hrow13 (congrArg (fun b : B ↦ support (H.row b)) h)
  have hb'1_mem_a'1 : b'₁ ∈ support (H'.col a'₁) := by simp [ha'1]
  have hb'1_mem_a'2 : b'₁ ∈ support (H'.col a'₂) := by simp [ha'2b1]
  have hb'2_mem_a'2 : b'₂ ∈ support (H'.col a'₂) := by simp [ha'2b2]
  have hb'2_mem_a'3 : b'₂ ∈ support (H'.col a'₃) := by simp [ha'3]
  have hb'12 : b'₁ ≠ b'₂ := by
    intro hEq
    subst hEq
    have hmem : b'₁ ∈ support (H'.col a'₁) ∩ support (H'.col a'₃) :=
      Finset.mem_inter.mpr ⟨hb'1_mem_a'1, hb'2_mem_a'3⟩
    rw [hcol13] at hmem
    exact Finset.notMem_empty b'₁ hmem
  have ha'12 : a'₁ ≠ a'₂ := fun h ↦
    ne_of_mem_of_inter_eq_singleton hb'2_mem_a'2 hb'12.symm
      (by rw [Finset.inter_comm]; exact hcol12)
      (congrArg (fun a' : A' ↦ support (H'.col a')) h.symm)
  have ha'23 : a'₂ ≠ a'₃ := fun h ↦
    ne_of_mem_of_inter_eq_singleton hb'1_mem_a'2 hb'12
      hcol23 (congrArg (fun a' : A' ↦ support (H'.col a')) h)
  have ha'13 : a'₁ ≠ a'₃ := fun h ↦
    ne_of_mem_of_inter_eq_empty hb'1_mem_a'1 hcol13 (congrArg (fun a' : A' ↦ support (H'.col a')) h)
  have hrow31 : support (H.row b₃) ∩ support (H.row b₁) = ∅ := by
    rw [Finset.inter_comm]
    exact hrow13
  have hcol31 : support (H'.col a'₃) ∩ support (H'.col a'₁) = ∅ := by
    rw [Finset.inter_comm]
    exact hcol13
  have hcheck : ∀ {u v : B} {u' v' : A'},
      (u ≠ v ∨ support (H'.col u') ∩ support (H'.col v') = ∅) →
      (u' ≠ v' ∨ support (H.row u) ∩ support (H.row v) = ∅) →
      Disjoint ((hgpCode H H').zSupport (u, u')) ((hgpCode H H').zSupport (v, v')) :=
    hgpCode_zSupport_disjoint_of_check_ne H H'
  fin_cases j <;> fin_cases k <;>
    first
    | exact absurd rfl hjk
    | exact absurd rfl hjk1
    | exact absurd rfl hkj1
    | (simp only [hgpEightCycleChecks]
       exact hcheck
         (by simp [hb12, hb12.symm, hb23, hb23.symm, hb13, hb13.symm, hcol13, hcol31])
         (by simp [ha'12, ha'12.symm, ha'23, ha'23.symm, ha'13, ha'13.symm, hrow13, hrow31]))

/-- **8-cycle product construction (`X`-check non-containment)**: if `a₁ ≠ a₂`, no `X`-check
`(a, b')` contains all 8 intersection qubits of `hgpEightCycleQubits`. -/
theorem hgpEightCycle_not_subset_xSupport [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (b₁ b₃ : B) {a₁ a₂ : A} (ha12 : a₁ ≠ a₂) (b'₁ b'₂ : B') (a'₁ a'₃ : A')
    (a : A) (b' : B') :
    ¬ (Finset.univ.image (hgpEightCycleQubits b₁ b₃ a₁ a₂ b'₁ b'₂ a'₁ a'₃) ⊆
        (hgpCode H H').xSupport (a, b')) := by
  intro hsub
  have h0 : Sum.inl (a₁, a'₁) ∈ (hgpCode H H').xSupport (a, b') :=
    hsub (Finset.mem_image_of_mem _ (Finset.mem_univ (0 : ZMod 8)))
  have h1 : Sum.inl (a₂, a'₁) ∈ (hgpCode H H').xSupport (a, b') :=
    hsub (Finset.mem_image_of_mem _ (Finset.mem_univ (1 : ZMod 8)))
  exact not_both_inl_mem_hgpCode_xSupport_of_ne H H' ha12 a'₁ a b' ⟨h0, h1⟩

end CycleIntersections

end QuantumCoding.CSSCode
