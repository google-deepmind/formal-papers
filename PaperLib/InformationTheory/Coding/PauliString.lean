module

public import PaperLib.InformationTheory.Coding.SymplecticCode
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

/-!
# Single-Site and Multi-Qubit Pauli String Operators

This module develops the algebra of single-site and multi-qubit Pauli string operators on
`QubitSpace n` indexed by binary symplectic vectors `v : Fin n ⊕ Fin n → ZMod 2`:

1. Single-site Pauli operators `sitePauliOp i a b` (`(0, 0) ↦ id`, `(1, 0) ↦ X_i`,
   `(0, 1) ↦ Z_i`, `(1, 1) ↦ Y_i`), symmetry, involution, distinct-site commutativity, and the
   same-site symplectic commutation law `sitePauliOp_comp_comm`.
2. Multi-qubit Pauli string operators `pauliStringOp v`, symmetry, involution, `ℓ²`-norm
   preservation, the symplectic commutation law `pauliStringOp_comp_comm`, equivalence
   `commute_pauliStringOp_iff`, multiplication phase laws `exists_phase_pauliStringOp_comp` and
   `exists_sign_pauliStringOp_comp`, and the computational-basis trace identity
   `sum_inner_ket_pauliStringOp`.
3. Public structural unfoldings `pauliStringOp_succ_apply`, `pauliStringOp_fin_one`,
   `pauliStringOp_fin_two`, and a concrete `n = 2` commutation witness
   `commute_pauliStringOp_witness_fin_two`.

## Main declarations

* `QuantumInformation.sitePauliOp`, `QuantumInformation.sitePauliOp_def`,
  `QuantumInformation.isSymmetric_sitePauliOp`, `QuantumInformation.sitePauliOp_comp_self`,
  `QuantumInformation.commute_sitePauliOp_of_ne`, `QuantumInformation.sitePauliOp_comp_comm`.
* `QuantumInformation.pauliStringOp`, `QuantumInformation.pauliStringOp_def`,
  `QuantumInformation.pauliStringOp_zero`, `QuantumInformation.isSymmetric_pauliStringOp`,
  `QuantumInformation.pauliStringOp_comp_self`,
  `QuantumInformation.pauliStringOp_apply_pauliStringOp`,
  `QuantumInformation.norm_pauliStringOp`, `QuantumInformation.pauliStringOp_comp_comm`,
  `QuantumInformation.commute_pauliStringOp_iff`,
  `QuantumInformation.exists_phase_pauliStringOp_comp`,
  `QuantumInformation.exists_sign_pauliStringOp_comp`,
  `QuantumInformation.sum_inner_ket_pauliStringOp`.
* `QuantumInformation.pauliStringOp_succ_apply`, `QuantumInformation.pauliStringOp_fin_one`,
  `QuantumInformation.pauliStringOp_fin_two`,
  `QuantumInformation.commute_pauliStringOp_witness_fin_two`.

## References

* Chaofeng Guan, Ruihu Li, Jingjie Lv, Zhi Ma, *Symplectic Self-Orthogonal Quasi-Cyclic Codes*,
  arXiv:2212.14225 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace QuantumInformation

open PaperLib.Coding TauCeti Finset
open scoped InnerProductSpace

/-! ### Single-site Pauli operators -/

section PauliStrings

private lemma zmod_two_eq_zero_or_one : ∀ z : ZMod 2, z = 0 ∨ z = 1
  | ⟨0, _⟩ => .inl rfl
  | ⟨1, _⟩ => .inr rfl

private lemma comp_rearrange {V : Type*} [AddCommMonoid V] [Module ℂ V]
    {A B C D : V →ₗ[ℂ] V} (hBC : B ∘ₗ C = C ∘ₗ B) :
    (A ∘ₗ B) ∘ₗ (C ∘ₗ D) = (A ∘ₗ C) ∘ₗ (B ∘ₗ D) := by
  ext ψ
  simp only [LinearMap.comp_apply]
  rw [← LinearMap.comp_apply B C, hBC, LinearMap.comp_apply]

private lemma comm_of_commutatorOp_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A B : V →ₗ[ℂ] V} (h : commutatorOp A B = 0) : A ∘ₗ B = B ∘ₗ A :=
  sub_eq_zero.mp h

/-- Single-site Pauli operator at qubit `i : Fin n` indexed by `(a, b) : ZMod 2 × ZMod 2`:
`(0, 0) ↦ id`, `(1, 0) ↦ X_i`, `(0, 1) ↦ Z_i`, `(1, 1) ↦ Y_i`. -/
noncomputable def sitePauliOp {n : ℕ} (i : Fin n) (a b : ZMod 2) :
    QubitSpace n →ₗ[ℂ] QubitSpace n :=
  if a = 0 then (if b = 0 then LinearMap.id else pauliZOp i)
  else (if b = 0 then pauliXOp i else pauliYOp i)

/-- Defining equation for `sitePauliOp`. -/
theorem sitePauliOp_def {n : ℕ} (i : Fin n) (a b : ZMod 2) :
    sitePauliOp i a b =
      if a = 0 then (if b = 0 then LinearMap.id else pauliZOp i)
      else (if b = 0 then pauliXOp i else pauliYOp i) := by
  rfl

@[simp]
theorem sitePauliOp_zero_zero {n : ℕ} (i : Fin n) : sitePauliOp i 0 0 = LinearMap.id := by
  simp [sitePauliOp_def]

@[simp]
theorem sitePauliOp_one_zero {n : ℕ} (i : Fin n) : sitePauliOp i 1 0 = pauliXOp i := by
  simp [sitePauliOp_def]

@[simp]
theorem sitePauliOp_zero_one {n : ℕ} (i : Fin n) : sitePauliOp i 0 1 = pauliZOp i := by
  simp [sitePauliOp_def]

@[simp]
theorem sitePauliOp_one_one {n : ℕ} (i : Fin n) : sitePauliOp i 1 1 = pauliYOp i := by
  simp [sitePauliOp_def]

/-- Every single-site Pauli operator `sitePauliOp i a b` is symmetric on `QubitSpace n`. -/
theorem isSymmetric_sitePauliOp {n : ℕ} (i : Fin n) (a b : ZMod 2) :
    (sitePauliOp i a b).IsSymmetric := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl
  · intro ψ φ; rfl
  · simpa using isSymmetric_pauliZOp i
  · simpa using isSymmetric_pauliXOp i
  · simpa using isSymmetric_pauliYOp i

/-- Every single-site Pauli operator is an involution. -/
@[simp]
theorem sitePauliOp_comp_self {n : ℕ} (i : Fin n) (a b : ZMod 2) :
    sitePauliOp i a b ∘ₗ sitePauliOp i a b = LinearMap.id := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> simp

private lemma pauliYOp_comp_pauliXOp_same {n : ℕ} (i : Fin n) :
    pauliYOp i ∘ₗ pauliXOp i = -Complex.I • pauliZOp i := by
  rw [eq_neg_of_add_eq_zero_right (anticommutatorOp_pauliXOp_pauliYOp_same i),
    pauliXOp_comp_pauliYOp_same, neg_smul]

private lemma pauliZOp_comp_pauliYOp_same {n : ℕ} (i : Fin n) :
    pauliZOp i ∘ₗ pauliYOp i = -Complex.I • pauliXOp i := by
  rw [eq_neg_of_add_eq_zero_right (anticommutatorOp_pauliYOp_pauliZOp_same i),
    pauliYOp_comp_pauliZOp_same, neg_smul]

private lemma pauliXOp_comp_pauliZOp_same {n : ℕ} (i : Fin n) :
    pauliXOp i ∘ₗ pauliZOp i = -Complex.I • pauliYOp i := by
  rw [eq_neg_of_add_eq_zero_left (anticommutatorOp_pauliXOp_pauliZOp_same i),
    pauliZOp_comp_pauliXOp_same, neg_smul]

/-- Single-site Pauli operators at distinct sites commute. -/
theorem commute_sitePauliOp_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a b c d : ZMod 2) :
    Commute (sitePauliOp i a b) (sitePauliOp j c d) := by
  change sitePauliOp i a b ∘ₗ sitePauliOp j c d = sitePauliOp j c d ∘ₗ sitePauliOp i a b
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one c with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one d with rfl | rfl <;>
    simp only [sitePauliOp_zero_zero, sitePauliOp_one_zero, sitePauliOp_zero_one,
      sitePauliOp_one_one, LinearMap.id_comp, LinearMap.comp_id]
  · exact comm_of_commutatorOp_eq_zero (commutatorOp_pauliZOp i j)
  · exact comm_of_commutatorOp_eq_zero (commutatorOp_pauliZOp_pauliXOp_of_ne hij)
  · exact (comm_of_commutatorOp_eq_zero (commutatorOp_pauliYOp_pauliZOp_of_ne hij.symm)).symm
  · exact comm_of_commutatorOp_eq_zero (commutatorOp_pauliXOp_pauliZOp_of_ne hij)
  · exact comm_of_commutatorOp_eq_zero (commutatorOp_pauliXOp i j)
  · exact comm_of_commutatorOp_eq_zero (commutatorOp_pauliXOp_pauliYOp_of_ne hij)
  · exact comm_of_commutatorOp_eq_zero (commutatorOp_pauliYOp_pauliZOp_of_ne hij)
  · exact (comm_of_commutatorOp_eq_zero (commutatorOp_pauliXOp_pauliYOp_of_ne hij.symm)).symm
  · exact comm_of_commutatorOp_eq_zero (commutatorOp_pauliYOp i j)

private lemma zmod_two_val_zero : (0 : ZMod 2).val = 0 := rfl

private lemma zmod_two_val_one : (1 : ZMod 2).val = 1 := rfl

/-- Same-site symplectic commutation law for `sitePauliOp`. -/
theorem sitePauliOp_comp_comm {n : ℕ} (i : Fin n) (a b c d : ZMod 2) :
    sitePauliOp i a b ∘ₗ sitePauliOp i c d =
      ((-1 : ℂ) ^ (a * d - b * c).val) • (sitePauliOp i c d ∘ₗ sitePauliOp i a b) := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one c with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one d with rfl | rfl <;>
    simp only [sitePauliOp_zero_zero, sitePauliOp_one_zero, sitePauliOp_zero_one,
      sitePauliOp_one_one, LinearMap.id_comp, LinearMap.comp_id, mul_zero, mul_one,
      sub_zero, zero_sub, sub_self, zmod_two_val_zero, pow_zero, one_smul]
  · rw [eq_neg_of_add_eq_zero_right (anticommutatorOp_pauliXOp_pauliZOp_same i)]
    norm_num [show (-1 : ZMod 2).val = 1 from rfl]
  · rw [eq_neg_of_add_eq_zero_right (anticommutatorOp_pauliYOp_pauliZOp_same i)]
    norm_num [show (-1 : ZMod 2).val = 1 from rfl]
  · rw [eq_neg_of_add_eq_zero_left (anticommutatorOp_pauliXOp_pauliZOp_same i)]
    norm_num [zmod_two_val_one]
  · rw [eq_neg_of_add_eq_zero_left (anticommutatorOp_pauliXOp_pauliYOp_same i)]
    norm_num [zmod_two_val_one]
  · rw [eq_neg_of_add_eq_zero_left (anticommutatorOp_pauliYOp_pauliZOp_same i)]
    norm_num [zmod_two_val_one]
  · rw [eq_neg_of_add_eq_zero_right (anticommutatorOp_pauliXOp_pauliYOp_same i)]
    norm_num [show (-1 : ZMod 2).val = 1 from rfl]

private lemma sitePauliOp_comp_eq_phase {n : ℕ} (i : Fin n) (a b c d : ZMod 2) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      sitePauliOp i a b ∘ₗ sitePauliOp i c d = z • sitePauliOp i (a + c) (b + d) := by
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one c with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one d with rfl | rfl
  all_goals solve
    | (refine ⟨1, by norm_num, ?_⟩; simp [h11])
    | (refine ⟨Complex.I, by simp, ?_⟩
       simp [h11, pauliZOp_comp_pauliXOp_same, pauliXOp_comp_pauliYOp_same,
         pauliYOp_comp_pauliZOp_same])
    | (refine ⟨-Complex.I, by simp, ?_⟩
       simp [h11, pauliZOp_comp_pauliYOp_same, pauliXOp_comp_pauliZOp_same,
         pauliYOp_comp_pauliXOp_same])

/-! ### Multi-qubit Pauli string operators -/

/-- Multi-qubit Pauli string operator `pauliStringOp v` on `QubitSpace n` associated with
symplectic vector `v : Fin n ⊕ Fin n → ZMod 2`, obtained by composing the single-site operators
`sitePauliOp i (v (.inl i)) (v (.inr i))` over `i ∈ List.finRange n`. -/
noncomputable def pauliStringOp {n : ℕ} (v : Fin n ⊕ Fin n → ZMod 2) :
    QubitSpace n →ₗ[ℂ] QubitSpace n :=
  (List.finRange n).foldr
    (fun i acc ↦ sitePauliOp i (v (.inl i)) (v (.inr i)) ∘ₗ acc) LinearMap.id

/-- Defining equation for `pauliStringOp`. -/
theorem pauliStringOp_def {n : ℕ} (v : Fin n ⊕ Fin n → ZMod 2) :
    pauliStringOp v = (List.finRange n).foldr
      (fun i acc ↦ sitePauliOp i (v (.inl i)) (v (.inr i)) ∘ₗ acc) LinearMap.id := by
  rfl

private noncomputable def pauliStringFold {n : ℕ} (v : Fin n ⊕ Fin n → ZMod 2) :
    List (Fin n) → (QubitSpace n →ₗ[ℂ] QubitSpace n) :=
  List.foldr (fun i acc ↦ sitePauliOp i (v (.inl i)) (v (.inr i)) ∘ₗ acc) LinearMap.id

private lemma pauliStringFold_nil {n : ℕ} (v : Fin n ⊕ Fin n → ZMod 2) :
    pauliStringFold v [] = LinearMap.id := by rfl

private lemma pauliStringFold_cons {n : ℕ} (v : Fin n ⊕ Fin n → ZMod 2) (i : Fin n)
    (l : List (Fin n)) :
    pauliStringFold v (i :: l) =
      sitePauliOp i (v (.inl i)) (v (.inr i)) ∘ₗ pauliStringFold v l := by rfl

private lemma pauliStringFold_zero {n : ℕ} (l : List (Fin n)) :
    pauliStringFold (0 : Fin n ⊕ Fin n → ZMod 2) l = LinearMap.id := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [pauliStringFold_cons, ih]

@[simp]
theorem pauliStringOp_zero {n : ℕ} :
    pauliStringOp (0 : Fin n ⊕ Fin n → ZMod 2) = LinearMap.id := by
  exact pauliStringFold_zero (List.finRange n)

private lemma sitePauliOp_comm_pauliStringFold {n : ℕ} {j : Fin n} (a b : ZMod 2)
    (v : Fin n ⊕ Fin n → ZMod 2) {l : List (Fin n)} (hj : j ∉ l) :
    sitePauliOp j a b ∘ₗ pauliStringFold v l =
      pauliStringFold v l ∘ₗ sitePauliOp j a b := by
  induction l with
  | nil => simp [pauliStringFold_nil]
  | cons i l ih =>
    have hcomm := commute_sitePauliOp_of_ne
      (fun h ↦ hj (List.mem_cons.mpr (.inl h))) a b (v (.inl i)) (v (.inr i))
    change sitePauliOp j a b ∘ₗ sitePauliOp i (v (.inl i)) (v (.inr i)) =
      sitePauliOp i (v (.inl i)) (v (.inr i)) ∘ₗ sitePauliOp j a b at hcomm
    rw [pauliStringFold_cons, ← LinearMap.comp_assoc, hcomm, LinearMap.comp_assoc,
      ih (fun h ↦ hj (List.mem_cons_of_mem i h)), ← LinearMap.comp_assoc]

private lemma pauliStringFold_perm {n : ℕ} (v : Fin n ⊕ Fin n → ZMod 2)
    {l₁ l₂ : List (Fin n)} (hperm : l₁.Perm l₂) (hl : l₁.Nodup) :
    pauliStringFold v l₁ = pauliStringFold v l₂ := by
  induction hperm with
  | nil => rfl
  | cons x _ ih =>
    rw [List.nodup_cons] at hl
    rw [pauliStringFold_cons, pauliStringFold_cons, ih hl.2]
  | swap x y l =>
    rw [List.nodup_cons, List.mem_cons, not_or] at hl
    have hcomm := commute_sitePauliOp_of_ne hl.1.1
      (v (.inl y)) (v (.inr y)) (v (.inl x)) (v (.inr x))
    change sitePauliOp y (v (.inl y)) (v (.inr y)) ∘ₗ sitePauliOp x (v (.inl x)) (v (.inr x)) =
      sitePauliOp x (v (.inl x)) (v (.inr x)) ∘ₗ sitePauliOp y (v (.inl y)) (v (.inr y)) at hcomm
    rw [pauliStringFold_cons, pauliStringFold_cons, pauliStringFold_cons, pauliStringFold_cons,
      ← LinearMap.comp_assoc, hcomm, LinearMap.comp_assoc]
  | trans h₁₂ _ ih₁ ih₂ => exact (ih₁ hl).trans (ih₂ (h₁₂.nodup_iff.mp hl))

private lemma isSymmetric_comp_of_comm {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A B : H →ₗ[ℂ] H} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hcomm : A ∘ₗ B = B ∘ₗ A) : (A ∘ₗ B).IsSymmetric := by
  intro ψ φ
  calc ⟪(A ∘ₗ B) ψ, φ⟫_ℂ = ⟪B ψ, A φ⟫_ℂ := hA (B ψ) φ
    _ = ⟪ψ, (B ∘ₗ A) φ⟫_ℂ := hB ψ (A φ)
    _ = ⟪ψ, (A ∘ₗ B) φ⟫_ℂ := by rw [hcomm]

private lemma isSymmetric_pauliStringFold {n : ℕ} (v : Fin n ⊕ Fin n → ZMod 2)
    {l : List (Fin n)} (hl : l.Nodup) : (pauliStringFold v l).IsSymmetric := by
  induction l with
  | nil => intro ψ φ; rfl
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    exact isSymmetric_comp_of_comm (isSymmetric_sitePauliOp i _ _) (ih hl.2)
      (sitePauliOp_comm_pauliStringFold _ _ v hl.1)

/-- Every multi-qubit Pauli string operator `pauliStringOp v` is symmetric on `QubitSpace n`. -/
theorem isSymmetric_pauliStringOp {n : ℕ} (v : Fin n ⊕ Fin n → ZMod 2) :
    (pauliStringOp v).IsSymmetric :=
  isSymmetric_pauliStringFold v (List.nodup_finRange n)

private lemma pauliStringFold_comp_self {n : ℕ} (v : Fin n ⊕ Fin n → ZMod 2)
    {l : List (Fin n)} (hl : l.Nodup) :
    pauliStringFold v l ∘ₗ pauliStringFold v l = LinearMap.id := by
  induction l with
  | nil => simp [pauliStringFold_nil]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [pauliStringFold_cons, comp_rearrange
      (sitePauliOp_comm_pauliStringFold (v (.inl i)) (v (.inr i)) v hl.1).symm,
      sitePauliOp_comp_self, ih hl.2, LinearMap.id_comp]

/-- Every multi-qubit Pauli string operator is an involution. -/
@[simp]
theorem pauliStringOp_comp_self {n : ℕ} (v : Fin n ⊕ Fin n → ZMod 2) :
    pauliStringOp v ∘ₗ pauliStringOp v = LinearMap.id :=
  pauliStringFold_comp_self v (List.nodup_finRange n)

/-- Applying `pauliStringOp v` twice to any vector `ψ` yields `ψ`. -/
@[simp]
theorem pauliStringOp_apply_pauliStringOp {n : ℕ} (v : Fin n ⊕ Fin n → ZMod 2)
    (ψ : QubitSpace n) :
    pauliStringOp v (pauliStringOp v ψ) = ψ :=
  DFunLike.congr_fun (pauliStringOp_comp_self v) ψ

/-- Every multi-qubit Pauli string operator preserves the `ℓ²` norm. -/
@[simp]
theorem norm_pauliStringOp {n : ℕ} (v : Fin n ⊕ Fin n → ZMod 2) (ψ : QubitSpace n) :
    ‖pauliStringOp v ψ‖ = ‖ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), ← isSymmetric_pauliStringOp v (pauliStringOp v ψ) ψ,
    pauliStringOp_apply_pauliStringOp, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

private lemma neg_one_pow_mod_two (m : ℕ) : (-1 : ℂ) ^ (m % 2) = (-1 : ℂ) ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m 2, pow_add, pow_mul]
  norm_num

private lemma neg_one_pow_zmod_two_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rw [ZMod.val_add, neg_one_pow_mod_two, pow_add]

private lemma pauliStringFold_comp_comm {n : ℕ} (v w : Fin n ⊕ Fin n → ZMod 2)
    {l : List (Fin n)} (hl : l.Nodup) :
    pauliStringFold v l ∘ₗ pauliStringFold w l =
      ((-1 : ℂ) ^ (∑ i ∈ l.toFinset,
        (v (.inl i) * w (.inr i) - v (.inr i) * w (.inl i))).val) •
        (pauliStringFold w l ∘ₗ pauliStringFold v l) := by
  induction l with
  | nil => simp [pauliStringFold_nil]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    have hsum : (∑ j ∈ (i :: l).toFinset,
        (v (.inl j) * w (.inr j) - v (.inr j) * w (.inl j))) =
        (v (.inl i) * w (.inr i) - v (.inr i) * w (.inl i)) +
          ∑ j ∈ l.toFinset, (v (.inl j) * w (.inr j) - v (.inr j) * w (.inl j)) := by
      rw [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hl.1)]
    have hcvw := sitePauliOp_comm_pauliStringFold (v (.inl i)) (v (.inr i)) w hl.1
    have hcwv := sitePauliOp_comm_pauliStringFold (w (.inl i)) (w (.inr i)) v hl.1
    rw [pauliStringFold_cons, pauliStringFold_cons, hsum, neg_one_pow_zmod_two_add,
      comp_rearrange hcwv.symm, sitePauliOp_comp_comm, ih hl.2,
      LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
      comp_rearrange hcvw.symm]

/-- **Symplectic commutation law for multi-qubit Pauli strings**:
`pauliStringOp v ∘ₗ pauliStringOp w` equals
`(-1) ^ (symplecticForm v w).val • (pauliStringOp w ∘ₗ pauliStringOp v)`. -/
theorem pauliStringOp_comp_comm {n : ℕ} (v w : Fin n ⊕ Fin n → ZMod 2) :
    pauliStringOp v ∘ₗ pauliStringOp w =
      ((-1 : ℂ) ^ (symplecticForm v w).val) •
        (pauliStringOp w ∘ₗ pauliStringOp v) := by
  have hfin : (List.finRange n).toFinset = Finset.univ := by ext i; simp
  have h := pauliStringFold_comp_comm v w (List.nodup_finRange n)
  rw [hfin] at h
  rw [← symplecticForm_def] at h
  exact h

/-- Two multi-qubit Pauli string operators commute if and only if their symplectic pairing
vanishes. -/
theorem commute_pauliStringOp_iff {n : ℕ} (v w : Fin n ⊕ Fin n → ZMod 2) :
    Commute (pauliStringOp v) (pauliStringOp w) ↔ symplecticForm v w = 0 := by
  change pauliStringOp v ∘ₗ pauliStringOp w = pauliStringOp w ∘ₗ pauliStringOp v ↔ _
  refine ⟨fun hcomm ↦ by_contra fun hne ↦ ?_, fun h0 ↦ by
    rw [pauliStringOp_comp_comm v w, h0, ZMod.val_zero, pow_zero, one_smul]⟩
  have h1 : symplecticForm v w = 1 := (zmod_two_eq_zero_or_one _).resolve_left hne
  have hneg := pauliStringOp_comp_comm v w
  rw [h1, zmod_two_val_one, pow_one, neg_one_smul, ← hcomm] at hneg
  have hket := congrArg (fun f : QubitSpace n →ₗ[ℂ] QubitSpace n ↦
    f (pauliStringOp w (pauliStringOp v (ket (fun _ ↦ false))))) hneg
  dsimp only [LinearMap.comp_apply, LinearMap.neg_apply] at hket
  rw [pauliStringOp_apply_pauliStringOp, pauliStringOp_apply_pauliStringOp] at hket
  have h2 : (2 : ℂ) • ket (fun _ : Fin n ↦ false) = 0 := by
    rw [two_smul]
    nth_rw 2 [hket]
    exact add_neg_cancel _
  exact ket_ne_zero (fun _ ↦ false) ((smul_eq_zero.mp h2).resolve_left (by norm_num))

private lemma pauliStringFold_comp_phase {n : ℕ} (v w : Fin n ⊕ Fin n → ZMod 2)
    {l : List (Fin n)} (hl : l.Nodup) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      pauliStringFold v l ∘ₗ pauliStringFold w l = c • pauliStringFold (v + w) l := by
  induction l with
  | nil => exact ⟨1, by norm_num, by simp [pauliStringFold_nil]⟩
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨c₁, hc₁, hsite⟩ := sitePauliOp_comp_eq_phase i
      (v (.inl i)) (v (.inr i)) (w (.inl i)) (w (.inr i))
    obtain ⟨c₂, hc₂, ih'⟩ := ih hl.2
    have hcwv := sitePauliOp_comm_pauliStringFold (w (.inl i)) (w (.inr i)) v hl.1
    refine ⟨c₁ * c₂, by rw [norm_mul, hc₁, hc₂, mul_one], ?_⟩
    rw [pauliStringFold_cons, pauliStringFold_cons, pauliStringFold_cons,
      comp_rearrange hcwv.symm, hsite, ih', LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
    rfl

/-- The product of two multi-qubit Pauli string operators equals `pauliStringOp (v + w)` up to a
unit-modulus scalar phase `c ∈ {±1, ±i}`. -/
theorem exists_phase_pauliStringOp_comp {n : ℕ} (v w : Fin n ⊕ Fin n → ZMod 2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ pauliStringOp v ∘ₗ pauliStringOp w = c • pauliStringOp (v + w) :=
  pauliStringFold_comp_phase v w (List.nodup_finRange n)

/-- When two symplectic vectors have vanishing symplectic pairing, their Pauli string product
equals `±pauliStringOp (v + w)`. -/
theorem exists_sign_pauliStringOp_comp {n : ℕ} {v w : Fin n ⊕ Fin n → ZMod 2}
    (hvw : symplecticForm v w = 0) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      pauliStringOp v ∘ₗ pauliStringOp w = s • pauliStringOp (v + w) := by
  obtain ⟨c, _, hcomp⟩ := exists_phase_pauliStringOp_comp v w
  have hcomm : pauliStringOp w ∘ₗ pauliStringOp v = pauliStringOp v ∘ₗ pauliStringOp w :=
    ((commute_pauliStringOp_iff v w).mpr hvw).symm
  have hsq1 : (pauliStringOp v ∘ₗ pauliStringOp w) ∘ₗ (pauliStringOp v ∘ₗ pauliStringOp w) =
      LinearMap.id := by
    rw [comp_rearrange hcomm, pauliStringOp_comp_self, pauliStringOp_comp_self, LinearMap.id_comp]
  have hsq2 : (c • pauliStringOp (v + w)) ∘ₗ (c • pauliStringOp (v + w)) =
      (c * c) • LinearMap.id := by
    rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, pauliStringOp_comp_self]
  rw [hcomp, hsq2] at hsq1
  have hket := congrArg (fun f : QubitSpace n →ₗ[ℂ] QubitSpace n ↦
    f (ket (fun _ ↦ false))) hsq1
  dsimp only [LinearMap.smul_apply, LinearMap.id_apply] at hket
  have hdiff : (c * c - 1) • ket (fun _ : Fin n ↦ false) = 0 := by
    rw [sub_smul, one_smul, hket, sub_self]
  have hcc : c ^ 2 = 1 := by
    rw [sq]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right (ket_ne_zero _))
  exact ⟨c, sq_eq_one_iff.mp hcc, hcomp⟩

private lemma sitePauliOp_ket_of_fst_ne_zero {n : ℕ} (i : Fin n) {a b : ZMod 2} (ha : a ≠ 0)
    (x : Fin n → Bool) :
    ∃ c : ℂ, sitePauliOp i a b (ket x) = c • ket (bitFlip i x) := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl
  · exact False.elim (ha rfl)
  · rcases zmod_two_eq_zero_or_one b with rfl | rfl
    · exact ⟨1, by rw [sitePauliOp_one_zero, pauliXOp_ket, one_smul]⟩
    · exact ⟨Complex.I * (bitSpin (x i) : ℂ), by rw [sitePauliOp_one_one, pauliYOp_ket]⟩

private lemma sitePauliOp_ket_zero {n : ℕ} (i : Fin n) (b : ZMod 2) (x : Fin n → Bool) :
    sitePauliOp i 0 b (ket x) = (if b = 0 then (1 : ℂ) else (bitSpin (x i) : ℂ)) • ket x := by
  rcases zmod_two_eq_zero_or_one b with rfl | rfl
  · simp
  · rw [sitePauliOp_zero_one, pauliZOp_ket]
    simp

private lemma pauliStringFold_ket_flip {n : ℕ} (v : Fin n ⊕ Fin n → ZMod 2) (l : List (Fin n))
    (hl : l.Nodup) (x : Fin n → Bool) :
    ∃ c : ℂ, pauliStringFold v l (ket x) =
      c • ket (fun j ↦ if j ∈ l ∧ v (.inl j) ≠ 0 then !(x j) else x j) := by
  induction l with
  | nil => exact ⟨1, by simp [pauliStringFold_nil]⟩
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨c₁, hc₁⟩ := ih hl.2
    let x' : Fin n → Bool := fun j ↦ if j ∈ l ∧ v (.inl j) ≠ 0 then !(x j) else x j
    by_cases hvi : v (.inl i) = 0
    · refine ⟨c₁ * (if v (.inr i) = 0 then 1 else (bitSpin (x' i) : ℂ)), ?_⟩
      rw [pauliStringFold_cons, LinearMap.comp_apply, hc₁, map_smul, hvi,
        sitePauliOp_ket_zero, smul_smul, mul_comm c₁]
      congr 2; ext j
      by_cases hj : j = i
      · subst hj; simp [hvi, hl.1]
      · simp [hj]
    · obtain ⟨c₂, hc₂⟩ := sitePauliOp_ket_of_fst_ne_zero i hvi x'
      refine ⟨c₁ * c₂, ?_⟩
      rw [pauliStringFold_cons, LinearMap.comp_apply, hc₁, map_smul, hc₂, smul_smul]
      congr 2; ext j
      by_cases hj : j = i
      · subst hj; simp [x', hl.1, hvi]
      · simp [bitFlip_apply, x', hj]

private lemma pauliStringFold_ket_of_left_eq_zero {n : ℕ} (v : Fin n ⊕ Fin n → ZMod 2)
    (hv : ∀ i : Fin n, v (.inl i) = 0) {l : List (Fin n)} (hl : l.Nodup) (x : Fin n → Bool) :
    pauliStringFold v l (ket x) =
      (∏ i ∈ l.toFinset, if v (.inr i) = 0 then (1 : ℂ) else (bitSpin (x i) : ℂ)) • ket x := by
  induction l with
  | nil => simp [pauliStringFold_nil]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [pauliStringFold_cons, LinearMap.comp_apply, ih hl.2, map_smul, hv i, sitePauliOp_ket_zero,
      smul_smul, mul_comm, List.toFinset_cons,
      Finset.prod_insert (List.mem_toFinset.not.mpr hl.1)]

/-- **Computational-basis trace formula for Pauli string operators**:
`∑ x, ⟪ket x, pauliStringOp v (ket x)⟫_ℂ = 2^n` if `v = 0` and `0` otherwise. -/
theorem sum_inner_ket_pauliStringOp {n : ℕ} (v : Fin n ⊕ Fin n → ZMod 2) :
    (∑ x : Fin n → Bool, ⟪ket x, pauliStringOp v (ket x)⟫_ℂ) =
      if v = 0 then (2 ^ n : ℂ) else 0 := by
  by_cases hleft : ∃ i₀ : Fin n, v (.inl i₀) ≠ 0
  · obtain ⟨i₀, hi₀⟩ := hleft
    have hvne : v ≠ 0 := fun h ↦ hi₀ (by rw [h]; rfl)
    simp only [hvne, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    obtain ⟨c, hc⟩ := pauliStringFold_ket_flip v (List.finRange n) (List.nodup_finRange n) x
    change ⟪ket x, pauliStringFold v (List.finRange n) (ket x)⟫_ℂ = 0
    rw [hc, inner_smul_right, inner_ket_of_ne, mul_zero]
    intro heq
    have hval := congrFun heq i₀
    simp only [List.mem_finRange, true_and, hi₀, ne_eq, not_false_eq_true, ite_true] at hval
    cases h : x i₀ <;> simp [h] at hval
  · push Not at hleft
    by_cases hright : ∃ i₀ : Fin n, v (.inr i₀) ≠ 0
    · obtain ⟨i₀, hi₀⟩ := hright
      have hvne : v ≠ 0 := fun h ↦ hi₀ (by rw [h]; rfl)
      simp only [hvne, ↓reduceIte]
      let f : (Fin n → Bool) → ℂ := fun x ↦
        ∏ i : Fin n, if v (.inr i) = 0 then (1 : ℂ) else (bitSpin (x i) : ℂ)
      have hterm : ∀ x : Fin n → Bool, ⟪ket x, pauliStringOp v (ket x)⟫_ℂ = f x := by
        intro x
        change ⟪ket x, pauliStringFold v (List.finRange n) (ket x)⟫_ℂ = f x
        rw [pauliStringFold_ket_of_left_eq_zero v hleft (List.nodup_finRange n) x,
          inner_smul_right, inner_ket_self, mul_one]
        congr 1; ext i; simp
      simp_rw [hterm]
      have hneg : ∀ x : Fin n → Bool, f (bitFlip i₀ x) = -f x := by
        intro x
        dsimp only [f]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        have hhead : (if v (.inr i₀) = 0 then (1 : ℂ) else (bitSpin (bitFlip i₀ x i₀) : ℂ)) =
            -(if v (.inr i₀) = 0 then (1 : ℂ) else (bitSpin (x i₀) : ℂ)) := by
          simp [hi₀, bitSpin_not]
        have htail : (∏ i ∈ Finset.univ.erase i₀,
              if v (.inr i) = 0 then (1 : ℂ) else (bitSpin (bitFlip i₀ x i) : ℂ)) =
            ∏ i ∈ Finset.univ.erase i₀,
              if v (.inr i) = 0 then (1 : ℂ) else (bitSpin (x i) : ℂ) :=
          Finset.prod_congr rfl fun j hj ↦ by rw [bitFlip_ne x (Finset.ne_of_mem_erase hj)]
        rw [hhead, htail, neg_mul]
      have hsum : ∑ x : Fin n → Bool, f (bitFlip i₀ x) = ∑ x : Fin n → Bool, f x :=
        Finset.sum_equiv (bitFlipEquiv i₀) (fun _ ↦ by simp) (fun _ _ ↦ rfl)
      simp_rw [hneg, Finset.sum_neg_distrib] at hsum
      have h2 : (2 : ℂ) * ∑ x : Fin n → Bool, f x = 0 := by linear_combination -hsum
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    · push Not at hright
      have hv0 : v = 0 := funext fun | .inl i => hleft i | .inr i => hright i
      simp only [hv0, ↓reduceIte, pauliStringOp_zero, LinearMap.id_apply, inner_ket_self,
        Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]

private lemma finRange_succ_perm_last_cons (n : ℕ) :
    (List.finRange (n + 1)).Perm (Fin.last n :: (List.finRange n).map Fin.castSucc) := by
  have hnodup₂ : (Fin.last n :: (List.finRange n).map Fin.castSucc).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, (List.nodup_finRange n).map (Fin.castSucc_injective n)⟩
    simp only [List.mem_map, List.mem_finRange, true_and, not_exists]
    exact fun i hi ↦ Fin.castSucc_ne_last i hi
  rw [List.perm_iff_count]
  intro k
  have hk₂ : k ∈ Fin.last n :: (List.finRange n).map Fin.castSucc :=
    Fin.lastCases List.mem_cons_self
      (fun i ↦ List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_finRange i))) k
  rw [List.count_eq_one_of_mem (List.nodup_finRange (n + 1)) (List.mem_finRange k),
    List.count_eq_one_of_mem hnodup₂ hk₂]

/-- Splitting the last qubit off `pauliStringOp` on `n + 1` qubits. -/
theorem pauliStringOp_succ_apply {n : ℕ} (v : Fin (n + 1) ⊕ Fin (n + 1) → ZMod 2)
    (ψ : QubitSpace (n + 1)) :
    pauliStringOp v ψ =
      (List.finRange n).foldr
        (fun i acc ↦ sitePauliOp i.castSucc (v (.inl i.castSucc)) (v (.inr i.castSucc)) ∘ₗ acc)
        LinearMap.id
        (sitePauliOp (Fin.last n) (v (.inl (Fin.last n))) (v (.inr (Fin.last n))) ψ) := by
  change pauliStringFold v (List.finRange (n + 1)) ψ = _
  rw [pauliStringFold_perm v (finRange_succ_perm_last_cons n) (List.nodup_finRange (n + 1)),
    pauliStringFold_cons, LinearMap.comp_apply]
  have hmem : Fin.last n ∉ (List.finRange n).map Fin.castSucc := by
    simp only [List.mem_map, List.mem_finRange, true_and, not_exists]
    exact fun i hi ↦ Fin.castSucc_ne_last i hi
  have hcomm := sitePauliOp_comm_pauliStringFold
    (v (.inl (Fin.last n))) (v (.inr (Fin.last n))) v hmem
  rw [← LinearMap.comp_apply, hcomm, LinearMap.comp_apply]
  change ((List.map Fin.castSucc (List.finRange n)).foldr
      (fun i acc ↦ sitePauliOp i (v (.inl i)) (v (.inr i)) ∘ₗ acc) LinearMap.id) _ = _
  rw [List.foldr_map]

/-- Single-qubit specialization of `pauliStringOp`. -/
theorem pauliStringOp_fin_one (v : Fin 1 ⊕ Fin 1 → ZMod 2) :
    pauliStringOp v = sitePauliOp 0 (v (.inl 0)) (v (.inr 0)) := by
  rw [pauliStringOp_def, List.finRange_succ, List.finRange_zero, List.map_nil,
    List.foldr_cons, List.foldr_nil, LinearMap.comp_id]

/-- Two-qubit specialization of `pauliStringOp`. -/
theorem pauliStringOp_fin_two (v : Fin 2 ⊕ Fin 2 → ZMod 2) :
    pauliStringOp v =
      sitePauliOp 0 (v (.inl 0)) (v (.inr 0)) ∘ₗ sitePauliOp 1 (v (.inl 1)) (v (.inr 1)) := by
  rw [pauliStringOp_def, show List.finRange 2 = [0, 1] from rfl,
    List.foldr_cons, List.foldr_cons, List.foldr_nil, LinearMap.comp_id]

/-- Concrete `n = 2` Pauli string commutation witness: `X_0` and `X_1` commute (symplectic pairing
`0`), whereas `X_0` and `Z_0` do not commute (symplectic pairing `1 ≠ 0`). -/
theorem commute_pauliStringOp_witness_fin_two :
    let x₀ : Fin 2 ⊕ Fin 2 → ZMod 2 := Sum.elim ![1, 0] ![0, 0]
    let x₁ : Fin 2 ⊕ Fin 2 → ZMod 2 := Sum.elim ![0, 1] ![0, 0]
    let z₀ : Fin 2 ⊕ Fin 2 → ZMod 2 := Sum.elim ![0, 0] ![1, 0]
    Commute (pauliStringOp x₀) (pauliStringOp x₁) ∧
      ¬ Commute (pauliStringOp x₀) (pauliStringOp z₀) := by
  intro x₀ x₁ z₀
  rw [commute_pauliStringOp_iff, commute_pauliStringOp_iff]
  constructor
  · simp [x₀, x₁, symplecticForm_sumElim]
  · simp [x₀, z₀, symplecticForm_sumElim, dotProduct, Fin.sum_univ_two]

end PauliStrings

end QuantumInformation
