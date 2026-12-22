module

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Data.ZMod.Defs

import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Basic

/-!
# Multi-Qubit Pauli Strings, Symplectic Inner Products, and Hilbert-Space Realizations

This module formalizes phase-free $n$-qubit and finite-indexed Pauli strings (`SinglePauli`,
`PauliString`), their binary symplectic decomposition into $X$- and $Z$-support vectors over
$\mathbb{F}_2$ (`pauliXPart`, `pauliZPart`, `pauliEquivXZ`), the symplectic inner product
(`symplecticInner`) and commutation predicate (`PauliCommutes`), and the faithful representation of
Pauli strings as unitary linear operators on `QubitSpace n` (`PauliString.toOp`), proving the
exact equivalence between operator commutation/anticommutation on `QubitSpace n` and vanishing/unit
symplectic inner product.

## Main declarations

- `PaperLib.QuantumInformation.SinglePauli`, `PaperLib.QuantumInformation.SinglePauli.xBit`,
  `PaperLib.QuantumInformation.SinglePauli.zBit`, `PaperLib.QuantumInformation.SinglePauli.ofXZ`,
  `PaperLib.QuantumInformation.SinglePauli.equivXZ`,
  `PaperLib.QuantumInformation.SinglePauli.toOp`:
  single-qubit Pauli letters $\{I, X, Z, Y\}$, symplectic coordinates, and single-site operators.
- `PaperLib.QuantumInformation.PauliString`, `PaperLib.QuantumInformation.pauliWeight`,
  `PaperLib.QuantumInformation.pauliXPart`, `PaperLib.QuantumInformation.pauliZPart`,
  `PaperLib.QuantumInformation.pauliOfXZ`, `PaperLib.QuantumInformation.pauliEquivXZ`,
  `PaperLib.QuantumInformation.pauliStringZ`, `PaperLib.QuantumInformation.pauliStringX`:
  finite-indexed Pauli strings, Hamming/Pauli weight, and binary symplectic isomorphism.
- `PaperLib.QuantumInformation.symplecticInner`, `PaperLib.QuantumInformation.PauliCommutes`:
  symplectic inner product over $\mathbb{F}_2$ and commutation predicate.
- `PaperLib.QuantumInformation.PauliString.toOp`,
  `PaperLib.QuantumInformation.commutatorOp_pauliString_toOp_eq_zero_iff`,
  `PaperLib.QuantumInformation.anticommutatorOp_pauliString_toOp_eq_zero_iff`:
  Hilbert-space operator realization on `QubitSpace n` and operator-symplectic equivalence.

## References

* Diego Forlivesi, Lorenzo Valentini, Marco Chiani, *Spanning Tree Matching Decoder for Quantum
  Surface Codes*, arXiv:2405.01151 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.QuantumInformation

open _root_.QuantumInformation

section SinglePauli

/-- Single-qubit phase-free Pauli letters $I, X, Z, Y$. -/
inductive SinglePauli : Type
  | I
  | X
  | Z
  | Y
  deriving DecidableEq, Repr

namespace SinglePauli

instance : Inhabited SinglePauli := ⟨.I⟩

instance : Fintype SinglePauli where
  elems := {.I, .X, .Z, .Y}
  complete p := by cases p <;> simp

/-- Binary $X$-component of a single-qubit Pauli letter ($1$ for $X, Y$; $0$ for $I, Z$). -/
@[expose]
def xBit : SinglePauli → ZMod 2
  | .I => 0
  | .X => 1
  | .Z => 0
  | .Y => 1

/-- Binary $Z$-component of a single-qubit Pauli letter ($1$ for $Z, Y$; $0$ for $I, X$). -/
@[expose]
def zBit : SinglePauli → ZMod 2
  | .I => 0
  | .X => 0
  | .Z => 1
  | .Y => 1

/-- Construct a single-qubit Pauli letter from its binary symplectic pair
$(x, z) \in \mathbb{F}_2^2$. -/
@[expose]
def ofXZ (x z : ZMod 2) : SinglePauli :=
  if x = 0 then (if z = 0 then .I else .Z) else (if z = 0 then .X else .Y)

@[simp, grind =]
lemma xBit_ofXZ (x z : ZMod 2) : (ofXZ x z).xBit = x := by
  fin_cases x <;> fin_cases z <;> rfl

@[simp, grind =]
lemma zBit_ofXZ (x z : ZMod 2) : (ofXZ x z).zBit = z := by
  fin_cases x <;> fin_cases z <;> rfl

@[simp, grind =]
lemma ofXZ_xBit_zBit (p : SinglePauli) : ofXZ p.xBit p.zBit = p := by
  cases p <;> rfl

/-- Canonical bijection between `SinglePauli` and $\mathbb{F}_2 \times \mathbb{F}_2$. -/
@[expose]
def equivXZ : SinglePauli ≃ ZMod 2 × ZMod 2 where
  toFun p := (p.xBit, p.zBit)
  invFun xz := ofXZ xz.1 xz.2
  left_inv := ofXZ_xBit_zBit
  right_inv xz := Prod.ext (xBit_ofXZ xz.1 xz.2) (zBit_ofXZ xz.1 xz.2)

/-- Realization of a single-qubit Pauli letter on qubit $i$ of `QubitSpace n`. -/
@[expose]
noncomputable def toOp {n : ℕ} (i : Fin n) : SinglePauli → (QubitSpace n →ₗ[ℂ] QubitSpace n)
  | .I => LinearMap.id
  | .X => pauliXOp i
  | .Z => pauliZOp i
  | .Y => pauliYOp i

@[simp]
lemma toOp_I {n : ℕ} (i : Fin n) : toOp i .I = LinearMap.id := rfl

@[simp]
lemma toOp_X {n : ℕ} (i : Fin n) : toOp i .X = pauliXOp i := rfl

@[simp]
lemma toOp_Z {n : ℕ} (i : Fin n) : toOp i .Z = pauliZOp i := rfl

@[simp]
lemma toOp_Y {n : ℕ} (i : Fin n) : toOp i .Y = pauliYOp i := rfl

/-- Every single-site Pauli operator squares to the identity on `QubitSpace n`. -/
@[simp]
lemma toOp_comp_self {n : ℕ} (i : Fin n) (p : SinglePauli) :
    p.toOp i ∘ₗ p.toOp i = LinearMap.id := by
  cases p <;> simp

/-- Single-site Pauli operators on distinct qubits $i \ne j$ commute. -/
lemma toOp_comp_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) (p q : SinglePauli) :
    p.toOp i ∘ₗ q.toOp j = q.toOp j ∘ₗ p.toOp i := by
  have hZX : pauliZOp i ∘ₗ pauliXOp j = pauliXOp j ∘ₗ pauliZOp i :=
    sub_eq_zero.mp (commutatorOp_pauliZOp_pauliXOp_of_ne hij)
  have hXZ : pauliXOp i ∘ₗ pauliZOp j = pauliZOp j ∘ₗ pauliXOp i :=
    sub_eq_zero.mp (commutatorOp_pauliXOp_pauliZOp_of_ne hij)
  have hXY : pauliXOp i ∘ₗ pauliYOp j = pauliYOp j ∘ₗ pauliXOp i :=
    sub_eq_zero.mp (commutatorOp_pauliXOp_pauliYOp_of_ne hij)
  have hYX : pauliYOp i ∘ₗ pauliXOp j = pauliXOp j ∘ₗ pauliYOp i :=
    (sub_eq_zero.mp (commutatorOp_pauliXOp_pauliYOp_of_ne hij.symm)).symm
  have hYZ : pauliYOp i ∘ₗ pauliZOp j = pauliZOp j ∘ₗ pauliYOp i :=
    sub_eq_zero.mp (commutatorOp_pauliYOp_pauliZOp_of_ne hij)
  have hZY : pauliZOp i ∘ₗ pauliYOp j = pauliYOp j ∘ₗ pauliZOp i :=
    (sub_eq_zero.mp (commutatorOp_pauliYOp_pauliZOp_of_ne hij.symm)).symm
  have hXX : pauliXOp i ∘ₗ pauliXOp j = pauliXOp j ∘ₗ pauliXOp i :=
    sub_eq_zero.mp (commutatorOp_pauliXOp i j)
  have hZZ : pauliZOp i ∘ₗ pauliZOp j = pauliZOp j ∘ₗ pauliZOp i :=
    sub_eq_zero.mp (commutatorOp_pauliZOp i j)
  have hYY : pauliYOp i ∘ₗ pauliYOp j = pauliYOp j ∘ₗ pauliYOp i :=
    sub_eq_zero.mp (commutatorOp_pauliYOp i j)
  cases p <;> cases q <;> simp [hZX, hXZ, hXY, hYX, hYZ, hZY, hXX, hZZ, hYY]

/-- Same-site composition law governed by the symplectic pairing
$x_1 z_2 + z_1 x_2 \in \mathbb{F}_2$. -/
lemma toOp_comp_same {n : ℕ} (i : Fin n) (p q : SinglePauli) :
    p.toOp i ∘ₗ q.toOp i =
      (if p.xBit * q.zBit + p.zBit * q.xBit = 0 then (1 : ℂ) else (-1 : ℂ)) •
        (q.toOp i ∘ₗ p.toOp i) := by
  have hXZ : pauliXOp i ∘ₗ pauliZOp i = -(pauliZOp i ∘ₗ pauliXOp i) :=
    eq_neg_of_add_eq_zero_left (anticommutatorOp_pauliXOp_pauliZOp_same i)
  have hZX : pauliZOp i ∘ₗ pauliXOp i = -(pauliXOp i ∘ₗ pauliZOp i) :=
    eq_neg_of_add_eq_zero_right (anticommutatorOp_pauliXOp_pauliZOp_same i)
  have hXY : pauliXOp i ∘ₗ pauliYOp i = -(pauliYOp i ∘ₗ pauliXOp i) :=
    eq_neg_of_add_eq_zero_left (anticommutatorOp_pauliXOp_pauliYOp_same i)
  have hYX : pauliYOp i ∘ₗ pauliXOp i = -(pauliXOp i ∘ₗ pauliYOp i) :=
    eq_neg_of_add_eq_zero_right (anticommutatorOp_pauliXOp_pauliYOp_same i)
  have hYZ : pauliYOp i ∘ₗ pauliZOp i = -(pauliZOp i ∘ₗ pauliYOp i) :=
    eq_neg_of_add_eq_zero_left (anticommutatorOp_pauliYOp_pauliZOp_same i)
  have hZY : pauliZOp i ∘ₗ pauliYOp i = -(pauliYOp i ∘ₗ pauliZOp i) :=
    eq_neg_of_add_eq_zero_right (anticommutatorOp_pauliYOp_pauliZOp_same i)
  cases p <;> cases q
  · simp [xBit, zBit]
  · simp [xBit, zBit]
  · simp [xBit, zBit]
  · simp [xBit, zBit]
  · simp [xBit, zBit]
  · simp only [toOp_X, xBit, zBit]; simp
  · rw [toOp_X, toOp_Z, hXZ]; simp only [xBit, zBit]; norm_num
  · rw [toOp_X, toOp_Y, hXY]; simp only [xBit, zBit]; norm_num
  · simp [xBit, zBit]
  · rw [toOp_Z, toOp_X, hZX]; simp only [xBit, zBit]; norm_num
  · simp only [toOp_Z, xBit, zBit]; simp
  · rw [toOp_Z, toOp_Y, hZY]; simp only [xBit, zBit]; norm_num
  · simp [xBit, zBit]
  · rw [toOp_Y, toOp_X, hYX]; simp only [xBit, zBit]; norm_num
  · rw [toOp_Y, toOp_Z, hYZ]; simp only [xBit, zBit]; norm_num
  · have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [xBit, zBit, h2]

end SinglePauli

end SinglePauli

section PauliStringDefs

private lemma zmod2_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A phase-free Pauli string on qubit index type $\iota$. -/
abbrev PauliString (ι : Type*) : Type _ := ι → SinglePauli

/-- The Pauli weight $w(P) = |\{i \in \iota : P_i \ne I\}|$ of a Pauli string. -/
@[expose]
def pauliWeight {ι : Type*} [Fintype ι] (p : PauliString ι) : ℕ :=
  (Finset.univ.filter fun i ↦ p i ≠ .I).card

/-- Definitional unfolding of `pauliWeight`. -/
lemma pauliWeight_def {ι : Type*} [Fintype ι] (p : PauliString ι) :
    pauliWeight p = (Finset.univ.filter fun i ↦ p i ≠ .I).card := rfl

/-- Binary $X$-support vector $x(P) \in \mathbb{F}_2^\iota$ of a Pauli string. -/
@[expose]
def pauliXPart {ι : Type*} (p : PauliString ι) : ι → ZMod 2 :=
  fun i ↦ (p i).xBit

/-- Binary $Z$-support vector $z(P) \in \mathbb{F}_2^\iota$ of a Pauli string. -/
@[expose]
def pauliZPart {ι : Type*} (p : PauliString ι) : ι → ZMod 2 :=
  fun i ↦ (p i).zBit

/-- Construct a Pauli string from its binary $X$- and $Z$-support vectors. -/
@[expose]
def pauliOfXZ {ι : Type*} (x z : ι → ZMod 2) : PauliString ι :=
  fun i ↦ SinglePauli.ofXZ (x i) (z i)

@[simp, grind =]
lemma pauliXPart_pauliOfXZ {ι : Type*} (x z : ι → ZMod 2) :
    pauliXPart (pauliOfXZ x z) = x := by
  ext i; simp [pauliXPart, pauliOfXZ]

@[simp, grind =]
lemma pauliZPart_pauliOfXZ {ι : Type*} (x z : ι → ZMod 2) :
    pauliZPart (pauliOfXZ x z) = z := by
  ext i; simp [pauliZPart, pauliOfXZ]

@[simp, grind =]
lemma pauliOfXZ_pauliXPart_pauliZPart {ι : Type*} (p : PauliString ι) :
    pauliOfXZ (pauliXPart p) (pauliZPart p) = p := by
  ext i; simp [pauliOfXZ, pauliXPart, pauliZPart]

/-- Canonical bijection `PauliString ι ≃ (ι → ZMod 2) × (ι → ZMod 2)`. -/
@[expose]
def pauliEquivXZ (ι : Type*) : PauliString ι ≃ (ι → ZMod 2) × (ι → ZMod 2) where
  toFun p := (pauliXPart p, pauliZPart p)
  invFun xz := pauliOfXZ xz.1 xz.2
  left_inv := pauliOfXZ_pauliXPart_pauliZPart
  right_inv xz := Prod.ext (pauliXPart_pauliOfXZ xz.1 xz.2) (pauliZPart_pauliOfXZ xz.1 xz.2)

/-- Pure Pauli-$Z$ string supported on $z \in \mathbb{F}_2^\iota$. -/
@[expose]
def pauliStringZ {ι : Type*} (z : ι → ZMod 2) : PauliString ι :=
  pauliOfXZ 0 z

/-- Pure Pauli-$X$ string supported on $x \in \mathbb{F}_2^\iota$. -/
@[expose]
def pauliStringX {ι : Type*} (x : ι → ZMod 2) : PauliString ι :=
  pauliOfXZ x 0

@[simp, grind =]
lemma pauliStringZ_apply_eq_ite {ι : Type*} (z : ι → ZMod 2) (i : ι) :
    pauliStringZ z i = if z i = 0 then .I else .Z := by
  simp [pauliStringZ, pauliOfXZ, SinglePauli.ofXZ]

@[simp, grind =]
lemma pauliXPart_pauliStringZ {ι : Type*} (z : ι → ZMod 2) :
    pauliXPart (pauliStringZ z) = 0 := by
  simp [pauliStringZ]

@[simp, grind =]
lemma pauliZPart_pauliStringZ {ι : Type*} (z : ι → ZMod 2) :
    pauliZPart (pauliStringZ z) = z := by
  simp [pauliStringZ]

@[simp, grind =]
lemma pauliXPart_pauliStringX {ι : Type*} (x : ι → ZMod 2) :
    pauliXPart (pauliStringX x) = x := by
  simp [pauliStringX]

@[simp, grind =]
lemma pauliZPart_pauliStringX {ι : Type*} (x : ι → ZMod 2) :
    pauliZPart (pauliStringX x) = 0 := by
  simp [pauliStringX]

/-- Symplectic inner product $\langle P, Q \rangle_{\mathrm{sp}} = x(P) \cdot z(Q) + z(P) \cdot x(Q)
\in \mathbb{F}_2$. -/
@[expose]
def symplecticInner {ι : Type*} [Fintype ι] (p q : PauliString ι) : ZMod 2 :=
  pauliXPart p ⬝ᵥ pauliZPart q + pauliZPart p ⬝ᵥ pauliXPart q

/-- Two Pauli strings commute iff their binary symplectic inner product vanishes. -/
@[expose]
def PauliCommutes {ι : Type*} [Fintype ι] (p q : PauliString ι) : Prop :=
  symplecticInner p q = 0

instance {ι : Type*} [Fintype ι] : DecidableRel (PauliCommutes (ι := ι)) :=
  fun p q ↦ inferInstanceAs (Decidable (symplecticInner p q = 0))

@[grind =]
lemma pauliCommutes_iff {ι : Type*} [Fintype ι] (p q : PauliString ι) :
    PauliCommutes p q ↔ symplecticInner p q = 0 := Iff.rfl

/-- Symplectic inner product is symmetric over $\mathbb{F}_2$. -/
lemma symplecticInner_comm {ι : Type*} [Fintype ι] (p q : PauliString ι) :
    symplecticInner p q = symplecticInner q p := by
  simp only [symplecticInner, dotProduct_comm]
  ring

/-- Commutation of Pauli strings is symmetric. -/
lemma pauliCommutes_comm {ι : Type*} [Fintype ι] {p q : PauliString ι} :
    PauliCommutes p q ↔ PauliCommutes q p := by
  rw [pauliCommutes_iff, symplecticInner_comm, pauliCommutes_iff]

/-- Every Pauli string commutes with itself. -/
@[simp]
lemma pauliCommutes_self {ι : Type*} [Fintype ι] (p : PauliString ι) :
    PauliCommutes p p := by
  simp only [pauliCommutes_iff, symplecticInner, dotProduct]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases zmod2_cases (pauliXPart p i) with hx | hx <;>
    rcases zmod2_cases (pauliZPart p i) with hz | hz <;>
    · rw [hx, hz]
      decide

/-- Any two pure Pauli-$Z$ strings commute. -/
@[simp]
lemma pauliCommutes_zString {ι : Type*} [Fintype ι] (z₁ z₂ : ι → ZMod 2) :
    PauliCommutes (pauliStringZ z₁) (pauliStringZ z₂) := by
  simp [pauliCommutes_iff, symplecticInner]

/-- Any two pure Pauli-$X$ strings commute. -/
@[simp]
lemma pauliCommutes_xString {ι : Type*} [Fintype ι] (x₁ x₂ : ι → ZMod 2) :
    PauliCommutes (pauliStringX x₁) (pauliStringX x₂) := by
  simp [pauliCommutes_iff, symplecticInner]

/-- A pure $X$-string and a pure $Z$-string commute iff their binary supports have dot product
zero. -/
@[simp, grind =]
lemma pauliCommutes_xString_zString_iff {ι : Type*} [Fintype ι] (x z : ι → ZMod 2) :
    PauliCommutes (pauliStringX x) (pauliStringZ z) ↔ x ⬝ᵥ z = 0 := by
  simp [pauliCommutes_iff, symplecticInner]

end PauliStringDefs

section HilbertSpaceBridge

private noncomputable def pauliListOp {n : ℕ} :
    List (Fin n × SinglePauli) → (QubitSpace n →ₗ[ℂ] QubitSpace n)
  | [] => LinearMap.id
  | (i, s) :: rest => s.toOp i ∘ₗ pauliListOp rest

private lemma pauliListOp_map_comp_of_notMem {n : ℕ} (i : Fin n) (s : SinglePauli)
    (q : PauliString (Fin n)) :
    ∀ l : List (Fin n), i ∉ l →
      s.toOp i ∘ₗ pauliListOp (l.map fun j ↦ (j, q j)) =
        pauliListOp (l.map fun j ↦ (j, q j)) ∘ₗ s.toOp i
  | [], _ => rfl
  | j :: rest, hi => by
    simp only [List.mem_cons, not_or] at hi
    rw [List.map_cons, pauliListOp, ← LinearMap.comp_assoc,
      SinglePauli.toOp_comp_of_ne hi.1 s (q j), LinearMap.comp_assoc,
      pauliListOp_map_comp_of_notMem i s q rest hi.2, ← LinearMap.comp_assoc]

private lemma pauliListOp_map_comm {n : ℕ} (p q : PauliString (Fin n)) :
    ∀ l : List (Fin n), l.Nodup →
      pauliListOp (l.map fun i ↦ (i, p i)) ∘ₗ pauliListOp (l.map fun i ↦ (i, q i)) =
        (if (∑ i ∈ l.toFinset, ((p i).xBit * (q i).zBit + (p i).zBit * (q i).xBit)) = 0
          then (1 : ℂ) else (-1 : ℂ)) •
          (pauliListOp (l.map fun i ↦ (i, q i)) ∘ₗ pauliListOp (l.map fun i ↦ (i, p i)))
  | [], _ => by simp [pauliListOp]
  | i :: tl, hnd => by
    simp only [List.nodup_cons] at hnd
    have htl := pauliListOp_map_comm p q tl hnd.2
    have h1 : (p i).toOp i ∘ₗ pauliListOp (tl.map fun j ↦ (j, q j)) =
        pauliListOp (tl.map fun j ↦ (j, q j)) ∘ₗ (p i).toOp i :=
      pauliListOp_map_comp_of_notMem i (p i) q tl hnd.1
    have h2 : (q i).toOp i ∘ₗ pauliListOp (tl.map fun j ↦ (j, p j)) =
        pauliListOp (tl.map fun j ↦ (j, p j)) ∘ₗ (q i).toOp i :=
      pauliListOp_map_comp_of_notMem i (q i) p tl hnd.1
    have hsame := SinglePauli.toOp_comp_same i (p i) (q i)
    simp only [List.map_cons, pauliListOp]
    have hcomp :
        ((p i).toOp i ∘ₗ pauliListOp (tl.map fun j ↦ (j, p j))) ∘ₗ
          ((q i).toOp i ∘ₗ pauliListOp (tl.map fun j ↦ (j, q j))) =
        ((if (p i).xBit * (q i).zBit + (p i).zBit * (q i).xBit = 0 then (1 : ℂ) else -1) *
          (if (∑ j ∈ tl.toFinset, ((p j).xBit * (q j).zBit + (p j).zBit * (q j).xBit)) = 0
            then (1 : ℂ) else -1)) •
          (((q i).toOp i ∘ₗ pauliListOp (tl.map fun j ↦ (j, q j))) ∘ₗ
            ((p i).toOp i ∘ₗ pauliListOp (tl.map fun j ↦ (j, p j)))) := by
      calc
        ((p i).toOp i ∘ₗ pauliListOp (tl.map fun j ↦ (j, p j))) ∘ₗ
            ((q i).toOp i ∘ₗ pauliListOp (tl.map fun j ↦ (j, q j)))
          = (p i).toOp i ∘ₗ ((pauliListOp (tl.map fun j ↦ (j, p j)) ∘ₗ (q i).toOp i) ∘ₗ
              pauliListOp (tl.map fun j ↦ (j, q j))) := by simp only [LinearMap.comp_assoc]
        _ = (p i).toOp i ∘ₗ (((q i).toOp i ∘ₗ pauliListOp (tl.map fun j ↦ (j, p j))) ∘ₗ
              pauliListOp (tl.map fun j ↦ (j, q j))) := by rw [← h2]
        _ = ((p i).toOp i ∘ₗ (q i).toOp i) ∘ₗ
              (pauliListOp (tl.map fun j ↦ (j, p j)) ∘ₗ
                pauliListOp (tl.map fun j ↦ (j, q j))) := by simp only [LinearMap.comp_assoc]
        _ = ((if (p i).xBit * (q i).zBit + (p i).zBit * (q i).xBit = 0 then (1 : ℂ) else -1) •
              ((q i).toOp i ∘ₗ (p i).toOp i)) ∘ₗ
            ((if (∑ j ∈ tl.toFinset, ((p j).xBit * (q j).zBit + (p j).zBit * (q j).xBit)) = 0
                then (1 : ℂ) else -1) •
              (pauliListOp (tl.map fun j ↦ (j, q j)) ∘ₗ
                pauliListOp (tl.map fun j ↦ (j, p j)))) := by rw [hsame, htl]
        _ = ((if (p i).xBit * (q i).zBit + (p i).zBit * (q i).xBit = 0 then (1 : ℂ) else -1) *
              (if (∑ j ∈ tl.toFinset, ((p j).xBit * (q j).zBit + (p j).zBit * (q j).xBit)) = 0
                then (1 : ℂ) else -1)) •
              (((q i).toOp i ∘ₗ (p i).toOp i) ∘ₗ
                (pauliListOp (tl.map fun j ↦ (j, q j)) ∘ₗ
                  pauliListOp (tl.map fun j ↦ (j, p j)))) := by
            rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
        _ = _ := by
          congr 1
          calc
            ((q i).toOp i ∘ₗ (p i).toOp i) ∘ₗ
                (pauliListOp (tl.map fun j ↦ (j, q j)) ∘ₗ
                  pauliListOp (tl.map fun j ↦ (j, p j)))
              = (q i).toOp i ∘ₗ (((p i).toOp i ∘ₗ pauliListOp (tl.map fun j ↦ (j, q j))) ∘ₗ
                  pauliListOp (tl.map fun j ↦ (j, p j))) := by simp only [LinearMap.comp_assoc]
            _ = (q i).toOp i ∘ₗ (((pauliListOp (tl.map fun j ↦ (j, q j)) ∘ₗ (p i).toOp i)) ∘ₗ
                  pauliListOp (tl.map fun j ↦ (j, p j))) := by rw [h1]
            _ = ((q i).toOp i ∘ₗ pauliListOp (tl.map fun j ↦ (j, q j))) ∘ₗ
                  ((p i).toOp i ∘ₗ pauliListOp (tl.map fun j ↦ (j, p j))) := by
                simp only [LinearMap.comp_assoc]
    rw [hcomp, List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hnd.1)]
    congr 1
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases zmod2_cases ((p i).xBit * (q i).zBit + (p i).zBit * (q i).xBit) with
      hb₁ | hb₁ <;>
      rcases zmod2_cases
        (∑ j ∈ tl.toFinset, ((p j).xBit * (q j).zBit + (p j).zBit * (q j).xBit)) with
        hb₂ | hb₂ <;>
      simp [hb₁, hb₂, h2]

/-- Realization of an $n$-qubit Pauli string $P$ as a unitary $\mathbb{C}$-linear operator on
`QubitSpace n`. -/
noncomputable def PauliString.toOp {n : ℕ} (p : PauliString (Fin n)) :
    QubitSpace n →ₗ[ℂ] QubitSpace n :=
  pauliListOp ((List.finRange n).map fun i ↦ (i, p i))

private lemma pauliListOp_ket_ne_zero {n : ℕ} :
    ∀ (l : List (Fin n × SinglePauli)) (x : Fin n → Bool), pauliListOp l (ket x) ≠ 0
  | [], x => ket_ne_zero x
  | (i, s) :: tl, x => by
    have hrec : pauliListOp tl (ket x) ≠ 0 := pauliListOp_ket_ne_zero tl x
    rw [pauliListOp, LinearMap.comp_apply]
    intro hzero
    have h2 : (s.toOp i ∘ₗ s.toOp i) (pauliListOp tl (ket x)) = 0 := by
      rw [LinearMap.comp_apply, hzero, map_zero]
    rw [SinglePauli.toOp_comp_self, LinearMap.id_apply] at h2
    exact hrec h2

private lemma pauliStringZ_single_comp {n : ℕ} (i : Fin n) (u v : ZMod 2) :
    (SinglePauli.ofXZ 0 u).toOp i ∘ₗ (SinglePauli.ofXZ 0 v).toOp i =
      (SinglePauli.ofXZ 0 (u + v)).toOp i := by
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases u with rfl | rfl <;>
    rcases zmod2_cases v with rfl | rfl <;>
    simp [SinglePauli.ofXZ, h2]

private lemma pauliListOp_map_zString_comp {n : ℕ} (u v : Fin n → ZMod 2) :
    ∀ l : List (Fin n),
      pauliListOp (l.map fun i ↦ (i, pauliStringZ u i)) ∘ₗ
        pauliListOp (l.map fun i ↦ (i, pauliStringZ v i)) =
      pauliListOp (l.map fun i ↦ (i, pauliStringZ (u + v) i))
  | [] => by simp [pauliListOp]
  | i :: tl => by
    simp only [List.map_cons, pauliListOp]
    have hcomm : (pauliStringZ v i).toOp i ∘ₗ
        pauliListOp (tl.map fun j ↦ (j, pauliStringZ u j)) =
        pauliListOp (tl.map fun j ↦ (j, pauliStringZ u j)) ∘ₗ (pauliStringZ v i).toOp i := by
      induction tl with
      | nil => rfl
      | cons j rest ih2 =>
        simp only [List.map_cons, pauliListOp]
        have hst : (pauliStringZ v i).toOp i ∘ₗ (pauliStringZ u j).toOp j =
            (pauliStringZ u j).toOp j ∘ₗ (pauliStringZ v i).toOp i := by
          by_cases hij : i = j
          · subst hij
            rcases zmod2_cases (v i) with hv | hv <;>
              rcases zmod2_cases (u i) with hu | hu <;>
              simp [pauliStringZ, pauliOfXZ, SinglePauli.ofXZ, hv, hu]
          · exact SinglePauli.toOp_comp_of_ne hij _ _
        rw [← LinearMap.comp_assoc, hst, LinearMap.comp_assoc, ih2, ← LinearMap.comp_assoc]
    have hsame : (pauliStringZ u i).toOp i ∘ₗ (pauliStringZ v i).toOp i =
        (pauliStringZ (u + v) i).toOp i :=
      pauliStringZ_single_comp i (u i) (v i)
    calc
      ((pauliStringZ u i).toOp i ∘ₗ pauliListOp (tl.map fun j ↦ (j, pauliStringZ u j))) ∘ₗ
          ((pauliStringZ v i).toOp i ∘ₗ pauliListOp (tl.map fun j ↦ (j, pauliStringZ v j)))
        = (pauliStringZ u i).toOp i ∘ₗ
            ((pauliListOp (tl.map fun j ↦ (j, pauliStringZ u j)) ∘ₗ
              (pauliStringZ v i).toOp i) ∘ₗ
              pauliListOp (tl.map fun j ↦ (j, pauliStringZ v j))) := by
          simp only [LinearMap.comp_assoc]
      _ = (pauliStringZ u i).toOp i ∘ₗ
            (((pauliStringZ v i).toOp i ∘ₗ
              pauliListOp (tl.map fun j ↦ (j, pauliStringZ u j))) ∘ₗ
              pauliListOp (tl.map fun j ↦ (j, pauliStringZ v j))) := by rw [← hcomm]
      _ = ((pauliStringZ u i).toOp i ∘ₗ (pauliStringZ v i).toOp i) ∘ₗ
            (pauliListOp (tl.map fun j ↦ (j, pauliStringZ u j)) ∘ₗ
              pauliListOp (tl.map fun j ↦ (j, pauliStringZ v j))) := by
          simp only [LinearMap.comp_assoc]
      _ = (pauliStringZ (u + v) i).toOp i ∘ₗ
            pauliListOp (tl.map fun j ↦ (j, pauliStringZ (u + v) j)) := by
          rw [hsame, pauliListOp_map_zString_comp u v tl]

/-- The zero pure Pauli-$Z$ string acts as the identity operator on `QubitSpace n`. -/
@[simp]
theorem pauliStringZ_toOp_zero {n : ℕ} :
    (pauliStringZ (0 : Fin n → ZMod 2)).toOp = LinearMap.id := by
  simp only [PauliString.toOp]
  induction (List.finRange n) with
  | nil => rfl
  | cons i tl ih =>
    rw [List.map_cons, pauliListOp, ih, LinearMap.comp_id]
    simp [pauliStringZ, pauliOfXZ, SinglePauli.ofXZ]

/-- Composition of pure Pauli-$Z$ string operators corresponds to binary vector addition:
$Z(u) \circ Z(v) = Z(u + v)$. -/
@[simp]
theorem pauliStringZ_toOp_comp {n : ℕ} (u v : Fin n → ZMod 2) :
    (pauliStringZ u).toOp ∘ₗ (pauliStringZ v).toOp = (pauliStringZ (u + v)).toOp := by
  simp only [PauliString.toOp]
  exact pauliListOp_map_zString_comp u v (List.finRange n)

private lemma pauliListOp_finRange_comp {n : ℕ} (p q : PauliString (Fin n)) :
    p.toOp ∘ₗ q.toOp =
      (if PauliCommutes p q then (1 : ℂ) else (-1 : ℂ)) • (q.toOp ∘ₗ p.toOp) := by
  have h := pauliListOp_map_comm p q (List.finRange n) (List.nodup_finRange n)
  have hfin : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by
    ext i; simp
  have hsum :
      (∑ i ∈ (List.finRange n).toFinset,
        ((p i).xBit * (q i).zBit + (p i).zBit * (q i).xBit)) = symplecticInner p q := by
    rw [hfin, symplecticInner, dotProduct, dotProduct, ← Finset.sum_add_distrib]
    rfl
  rw [hsum] at h
  simp only [PauliString.toOp, pauliCommutes_iff]
  exact h

private lemma pauliString_toOp_comp_ket_ne_zero {n : ℕ} (p q : PauliString (Fin n)) :
    (q.toOp ∘ₗ p.toOp) (ket default) ≠ 0 := by
  rw [LinearMap.comp_apply, PauliString.toOp, PauliString.toOp]
  have hp : pauliListOp ((List.finRange n).map fun i ↦ (i, p i)) (ket default) ≠ 0 :=
    pauliListOp_ket_ne_zero _ default
  generalize pauliListOp ((List.finRange n).map fun i ↦ (i, p i)) (ket default) = ψ at hp ⊢
  induction (List.finRange n) with
  | nil => exact hp
  | cons i tl ih =>
    rw [List.map_cons, pauliListOp, LinearMap.comp_apply]
    intro h0
    have h2 : ((q i).toOp i ∘ₗ (q i).toOp i)
        (pauliListOp (tl.map fun j ↦ (j, q j)) ψ) = 0 := by
      rw [LinearMap.comp_apply, h0, map_zero]
    rw [SinglePauli.toOp_comp_self, LinearMap.id_apply] at h2
    exact ih h2

/-- Fundamental operator commutation law on `QubitSpace n`: two Pauli strings commute as linear
operators on `QubitSpace n` if and only if their binary symplectic inner product vanishes. -/
theorem commutatorOp_pauliString_toOp_eq_zero_iff {n : ℕ} (p q : PauliString (Fin n)) :
    commutatorOp p.toOp q.toOp = 0 ↔ PauliCommutes p q := by
  rw [commutatorOp_def, pauliListOp_finRange_comp p q]
  split_ifs with hcomm
  · rw [one_smul, sub_self]
    exact iff_of_true rfl hcomm
  · have hsub : (-1 : ℂ) • (q.toOp ∘ₗ p.toOp) - (q.toOp ∘ₗ p.toOp) =
        ((-1 : ℂ) - 1) • (q.toOp ∘ₗ p.toOp) := by
      rw [sub_smul, one_smul]
    rw [hsub, smul_eq_zero]
    have hcoeff : (-1 : ℂ) - 1 ≠ 0 := by norm_num
    have hne : q.toOp ∘ₗ p.toOp ≠ 0 := fun h0 ↦
      pauliString_toOp_comp_ket_ne_zero p q (by rw [h0]; rfl)
    simp only [hcoeff, hne, or_self, false_iff]
    exact hcomm

/-- Anticommutation characterization on `QubitSpace n`: two Pauli strings anticommute as linear
operators on `QubitSpace n` if and only if they fail to commute symplectically. -/
theorem anticommutatorOp_pauliString_toOp_eq_zero_iff {n : ℕ} (p q : PauliString (Fin n)) :
    anticommutatorOp p.toOp q.toOp = 0 ↔ ¬ PauliCommutes p q := by
  rw [anticommutatorOp_def, pauliListOp_finRange_comp p q]
  split_ifs with hcomm
  · have hadd : (1 : ℂ) • (q.toOp ∘ₗ p.toOp) + (q.toOp ∘ₗ p.toOp) =
        ((1 : ℂ) + 1) • (q.toOp ∘ₗ p.toOp) := by
      rw [add_smul, one_smul]
    rw [hadd, smul_eq_zero]
    have hcoeff : (1 : ℂ) + 1 ≠ 0 := by norm_num
    have hne : q.toOp ∘ₗ p.toOp ≠ 0 := fun h0 ↦
      pauliString_toOp_comp_ket_ne_zero p q (by rw [h0]; rfl)
    simp only [hcoeff, hne, or_self, false_iff, not_not]
    exact hcomm
  · rw [neg_smul, one_smul, neg_add_cancel]
    exact iff_of_true rfl hcomm

/-- Witness on `QubitSpace 2`: $X_0$ and $Z_0$ fail to commute both symplectically and as
Hilbert-space operators. -/
theorem pauliX0_not_comm_pauliZ0 :
    commutatorOp (pauliStringX ![1, 0]).toOp (pauliStringZ ![1, 0]).toOp ≠ 0 := by
  rw [ne_eq, commutatorOp_pauliString_toOp_eq_zero_iff]
  decide

/-- Witness on `QubitSpace 2`: $X_0$ and $Z_1$ commute both symplectically and as Hilbert-space
operators. -/
theorem pauliX0_comm_pauliZ1 :
    commutatorOp (pauliStringX ![1, 0]).toOp (pauliStringZ ![0, 1]).toOp = 0 := by
  rw [commutatorOp_pauliString_toOp_eq_zero_iff]
  decide

end HilbertSpaceBridge

end PaperLib.QuantumInformation
