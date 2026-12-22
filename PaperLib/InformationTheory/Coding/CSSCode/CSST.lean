module

public import PaperLib.InformationTheory.Coding.CSS
public import PaperLib.InformationTheory.Coding.SchurProduct.RelativeHull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ENat.Lattice
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Tactic.FinCases

/-!
# Quantum CSS Codes, Extended Minimum Distance, and Binary CSS-T Pairs

This module specializes the canonical CSS stabilizer and distance API from
`PaperLib.InformationTheory.Coding.CSS` to binary Pauli `X` and `Z` operators
`QuantumCoding.pauliXOn`, `QuantumCoding.pauliZOn` on `EuclideanSpace ℂ (ι → ZMod 2)`,
the binary CSS stabilizer code `QuantumCoding.cssStabilizerCode C₁ C₂`, exact CSS minimum
distances `cssDistENat` and `cssDist`, and binary CSS-T pairs `QuantumCoding.IsCSSTPair` and
their poset `QuantumCoding.CSSTPair`.

## Main declarations

* `QuantumCoding.pauliXOn`, `QuantumCoding.pauliZOn`: unitary bit-flip and phase-flip Pauli
  operators on `EuclideanSpace ℂ (ι → ZMod 2)` (factoring `pauliZOn` onto `Coding.stdQuditPauli`).
* `QuantumCoding.cssStabilizerCode`, `QuantumCoding.finrank_cssStabilizerCode`: the stabilizer
  quantum code `Q(C₁, C₂)` of complex dimension `2 ^ (dim C₁ - dim C₂)` (backed by
  `Coding.cssStabilizerSubspace`).
* `QuantumCoding.cssDistX`, `QuantumCoding.cssDistZ`, `QuantumCoding.cssDistENat`,
  `QuantumCoding.cssDist`, `QuantumCoding.cssDistENat_eq_supportWeight_sInf`: exact CSS quantum
  minimum distance (backed by `Coding.cssDistanceENat` and `Set.hammingMinWeightENat`) and its
  equivalence to minimum support weight in `N(S) \ S`.
* `QuantumCoding.IsCSSTPair`, `QuantumCoding.CSSTPair`,
  `QuantumCoding.cssDistENat_ge_of_isCSSTPair`, `QuantumCoding.CSSTPair.isMaxSecond_iff`,
  `QuantumCoding.witness_eight_three_two_csst`:
  algebraic characterization, distance bound, and `[[8, 3, 2]]` witness for binary CSS-T pairs.

## References

* A. R. Calderbank and P. W. Shor, "Good quantum error-correcting codes exist",
  *Phys. Rev. A* 54 (1996), 1098–1105.
* A. Steane, "Multiple-particle interference and quantum error correction",
  *Proc. R. Soc. Lond. A* 452 (1996), 2551–2577.
* N. Rengaswamy, R. Calderbank, M. Newman, and H. D. Pfister, "On optimality of CSS codes for
  transversal T", *IEEE J. Sel. Areas Inf. Theory* 1(2) (2020), 499–514.
* E. Camps-Moreno, H. H. López, G. L. Matthews, D. Ruano, R. San-José, and I. Soprunov,
  "An algebraic characterization of binary CSS-T codes and cyclic CSS-T codes for quantum fault
  tolerance", *Quantum Inf. Process.* 23(6) (2024).
* Eduardo Camps-Moreno, Hiram H. López, Gretchen L. Matthews, Diego Ruano, Rodrigo San-José, et
  al., *Binary Triorthogonal and CSS-T Codes for Quantum Error Correction*, arXiv:2408.02916
  (2024) (source licensed under CC BY 4.0).
-/

public section

/-! ### Quantum CSS and CSS-T codes -/
namespace QuantumCoding

open Matrix Submodule TauCeti

section PauliOperators

variable {ι : Type*}

/-- Multi-qubit Pauli `X^a` operator acting on `EuclideanSpace ℂ (ι → ZMod 2)`. -/
noncomputable def pauliXOn (a : ι → ZMod 2) :
    EuclideanSpace ℂ (ι → ZMod 2) →ₗ[ℂ] EuclideanSpace ℂ (ι → ZMod 2) where
  toFun ψ := (EuclideanSpace.equiv (ι → ZMod 2) ℂ).symm fun v ↦ ψ (v + a)
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

/-- Evaluation of `pauliXOn a ψ` at computational basis index `v`. -/
@[simp]
theorem pauliXOn_apply (a : ι → ZMod 2) (ψ : EuclideanSpace ℂ (ι → ZMod 2))
    (v : ι → ZMod 2) :
    pauliXOn a ψ v = ψ (v + a) := by rfl

@[simp]
theorem pauliXOn_zero :
    (pauliXOn (0 : ι → ZMod 2)) = LinearMap.id := by
  ext1 ψ
  ext v
  simp

/-- Composition of bit-flip Pauli operators `X^{a₁}` and `X^{a₂}` equals `X^{a₁ + a₂}`. -/
theorem pauliXOn_comp (a₁ a₂ : ι → ZMod 2) :
    pauliXOn a₁ ∘ₗ pauliXOn a₂ = pauliXOn (a₁ + a₂) := by
  ext1 ψ
  ext v
  simp [add_assoc, add_comm a₁ a₂]

section FintypePauli

variable [Fintype ι]

/-- Over finite index sets, `pauliXOn a` agrees with `Coding.stdQuditPauli a 0`. -/
theorem pauliXOn_eq_stdQuditPauli (a : ι → ZMod 2) :
    pauliXOn a = Coding.stdQuditPauli a 0 := by
  ext ψ v
  have hsub : v + a = v - a := funext fun i ↦
    (by decide : ∀ x y : ZMod 2, x + y = x - y) (v i) (a i)
  simp [pauliXOn_apply, Coding.stdQuditPauli_apply, hsub]

/-- Multi-qubit Pauli `Z^b` operator acting on `EuclideanSpace ℂ (ι → ZMod 2)`, backed by
`Coding.stdQuditPauli 0 b`. -/
noncomputable def pauliZOn (b : ι → ZMod 2) :
    EuclideanSpace ℂ (ι → ZMod 2) →ₗ[ℂ] EuclideanSpace ℂ (ι → ZMod 2) :=
  Coding.stdQuditPauli 0 b

/-- Evaluation of `pauliZOn b ψ` at computational basis index `v`. -/
@[simp]
theorem pauliZOn_apply (b : ι → ZMod 2) (ψ : EuclideanSpace ℂ (ι → ZMod 2))
    (v : ι → ZMod 2) :
    pauliZOn b ψ v = ((-1 : ℂ) ^ (b ⬝ᵥ v).val) * ψ v := by
  unfold pauliZOn
  simp [Coding.stdQuditPauli_apply]

@[simp]
theorem pauliZOn_zero :
    (pauliZOn (0 : ι → ZMod 2)) = LinearMap.id := by
  unfold pauliZOn
  exact Coding.stdQuditPauli_zero_zero

/-- Composition of phase-flip Pauli operators `Z^{b₁}` and `Z^{b₂}` equals `Z^{b₁ + b₂}`. -/
theorem pauliZOn_comp (b₁ b₂ : ι → ZMod 2) :
    pauliZOn b₁ ∘ₗ pauliZOn b₂ = pauliZOn (b₁ + b₂) := by
  simp only [pauliZOn, Coding.stdQuditPauli_def]
  rw [Coding.quditPauli_comp_quditPauli]
  simp

/-- `pauliXOn a` is unitary on `EuclideanSpace ℂ (ι → ZMod 2)`. -/
theorem inner_pauliXOn [DecidableEq ι] (a : ι → ZMod 2)
    (φ ψ : EuclideanSpace ℂ (ι → ZMod 2)) :
    inner ℂ (pauliXOn a φ) (pauliXOn a ψ) = inner ℂ φ ψ := by
  rw [pauliXOn_eq_stdQuditPauli]
  exact Coding.inner_stdQuditPauli a 0 φ ψ

/-- `pauliZOn b` is unitary on `EuclideanSpace ℂ (ι → ZMod 2)`. -/
theorem inner_pauliZOn [DecidableEq ι] (b : ι → ZMod 2)
    (φ ψ : EuclideanSpace ℂ (ι → ZMod 2)) :
    inner ℂ (pauliZOn b φ) (pauliZOn b ψ) = inner ℂ φ ψ :=
  Coding.inner_stdQuditPauli 0 b φ ψ

/-- Pauli commutation relation `X^a Z^b = (-1)^{a · b} Z^b X^a`. -/
theorem pauliXOn_comp_pauliZOn (a b : ι → ZMod 2) :
    pauliXOn a ∘ₗ pauliZOn b =
      ((-1 : ℂ) ^ (a ⬝ᵥ b).val) • (pauliZOn b ∘ₗ pauliXOn a) := by
  rw [pauliXOn_eq_stdQuditPauli]
  simp only [pauliZOn, Coding.stdQuditPauli_def]
  rw [Coding.quditPauli_comm_quditPauli]
  have hneg : -(b ⬝ᵥ a) = a ⬝ᵥ b := by
    rw [dotProduct_comm]
    exact (by decide : ∀ x : ZMod 2, -x = x) (a ⬝ᵥ b)
  simp [hneg]

/-- `pauliXOn a` and `pauliZOn b` commute iff `a ⬝ᵥ b = 0`. -/
theorem commute_pauliXOn_pauliZOn_iff (a b : ι → ZMod 2) :
    pauliXOn a ∘ₗ pauliZOn b = pauliZOn b ∘ₗ pauliXOn a ↔ a ⬝ᵥ b = 0 := by
  rw [pauliXOn_comp_pauliZOn]
  constructor
  · intro h
    classical
    let e0 : EuclideanSpace ℂ (ι → ZMod 2) :=
      (EuclideanSpace.equiv (ι → ZMod 2) ℂ).symm fun v ↦ if v = 0 then 1 else 0
    have hev := congrFun (congrArg (fun f ↦ f e0) h) a
    have hadd : a + a = 0 :=
      funext fun i ↦ (by decide : ∀ x : ZMod 2, x + x = 0) (a i)
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, pauliZOn_apply, pauliXOn_apply,
      PiLp.smul_apply, smul_eq_mul] at hev
    change ((-1 : ℂ) ^ (a ⬝ᵥ b).val) * ((-1 : ℂ) ^ (b ⬝ᵥ a).val * (e0 (a + a))) =
      ((-1 : ℂ) ^ (b ⬝ᵥ a).val) * (e0 (a + a)) at hev
    have he0 : e0 (a + a) = 1 := by simp [e0, hadd]
    rw [he0, mul_one] at hev
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (a ⬝ᵥ b) with hab | hab
    · exact hab
    · exfalso
      rw [hab, ZMod.val_one, pow_one, neg_one_mul] at hev
      have hnz : (-1 : ℂ) ^ (b ⬝ᵥ a).val ≠ 0 := by
        rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (b ⬝ᵥ a) with hba | hba <;>
          simp [hba]
      have heq : (-1 : ℂ) = 1 := by
        have h' : (-1 : ℂ) * ((-1 : ℂ) ^ (b ⬝ᵥ a).val) =
            1 * ((-1 : ℂ) ^ (b ⬝ᵥ a).val) := by
          simpa [one_mul, neg_one_mul] using hev
        exact mul_right_cancel₀ hnz h'
      norm_num at heq
  · intro hab
    simp [hab]

end FintypePauli

end PauliOperators

/-! ### CSS stabilizer subspace and Hilbert space dimension -/
section CSSStabilizer

variable {ι : Type*} [Fintype ι]

/-- The quantum CSS stabilizer code `Q(C₁, C₂)` with `X`-stabilizers in `C₂` and
`Z`-stabilizers in `C₁^⊥`, realized as `Coding.cssStabilizerSubspace C₂ C₁.euclideanDual` inside
`EuclideanSpace ℂ (ι → ZMod 2)`. -/
noncomputable def cssStabilizerCode (C₁ C₂ : LinearCode (ZMod 2) ι) :
    Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)) :=
  Coding.cssStabilizerSubspace C₂ C₁.euclideanDual

/-- Membership in `cssStabilizerCode C₁ C₂`. -/
@[simp]
theorem mem_cssStabilizerCode {C₁ C₂ : LinearCode (ZMod 2) ι}
    {ψ : EuclideanSpace ℂ (ι → ZMod 2)} :
    ψ ∈ cssStabilizerCode C₁ C₂ ↔
      (∀ a ∈ C₂, pauliXOn a ψ = ψ) ∧
      (∀ b ∈ C₁.euclideanDual, pauliZOn b ψ = ψ) := by
  simp only [cssStabilizerCode, Coding.mem_cssStabilizerSubspace_iff,
    pauliXOn_eq_stdQuditPauli, pauliZOn]

/-- Linear equivalence between functions on `C₁ ⧸ (C₂.comap C₁.subtype)` and
`cssStabilizerCode C₁ C₂` when `C₂ ≤ C₁`. -/
noncomputable def cssStabilizerCodeEquiv {C₁ C₂ : LinearCode (ZMod 2) ι} (h : C₂ ≤ C₁) :
    ((C₁ ⧸ C₂.comap C₁.subtype) → ℂ) ≃ₗ[ℂ] cssStabilizerCode C₁ C₂ :=
  (Coding.cssCosetFunEquiv h).trans
    (LinearEquiv.ofEq _ _ (Coding.cssStabilizerSubspace_eq_cssQuantumCode h).symm)

/-- Forward evaluation of `cssStabilizerCodeEquiv` at a codeword `v ∈ C₁`. -/
@[simp]
theorem cssStabilizerCodeEquiv_apply_of_mem {C₁ C₂ : LinearCode (ZMod 2) ι} (h : C₂ ≤ C₁)
    (g : (C₁ ⧸ C₂.comap C₁.subtype) → ℂ) {v : ι → ZMod 2} (hv : v ∈ C₁) :
    (cssStabilizerCodeEquiv h g : EuclideanSpace ℂ (ι → ZMod 2)) v =
      g (Submodule.Quotient.mk ⟨v, hv⟩) := by
  unfold cssStabilizerCodeEquiv
  exact Coding.cssCosetFunEquiv_apply_of_mem h g hv

/-- Forward evaluation of `cssStabilizerCodeEquiv` outside `C₁` (`v ∉ C₁`). -/
@[simp]
theorem cssStabilizerCodeEquiv_apply_of_notMem {C₁ C₂ : LinearCode (ZMod 2) ι} (h : C₂ ≤ C₁)
    (g : (C₁ ⧸ C₂.comap C₁.subtype) → ℂ) {v : ι → ZMod 2} (hv : v ∉ C₁) :
    (cssStabilizerCodeEquiv h g : EuclideanSpace ℂ (ι → ZMod 2)) v = 0 := by
  unfold cssStabilizerCodeEquiv
  exact Coding.cssCosetFunEquiv_apply_of_notMem h g hv

/-- Inverse evaluation of `cssStabilizerCodeEquiv` on a coset `Submodule.Quotient.mk x`. -/
@[simp]
theorem cssStabilizerCodeEquiv_symm_apply_mk {C₁ C₂ : LinearCode (ZMod 2) ι} (h : C₂ ≤ C₁)
    (ψ : cssStabilizerCode C₁ C₂) (x : C₁) :
    (cssStabilizerCodeEquiv h).symm ψ (Submodule.Quotient.mk x) =
      (ψ : EuclideanSpace ℂ (ι → ZMod 2)) (x : ι → ZMod 2) := by
  unfold cssStabilizerCodeEquiv
  exact Coding.cssCosetFunEquiv_symm_apply_mk h ⟨ψ.val, _⟩ x

/-- Complex dimension of `cssStabilizerCode C₁ C₂`: `dim_ℂ Q(C₁, C₂) = 2 ^ (dim C₁ - dim C₂)`
when `C₂ ≤ C₁`. -/
theorem finrank_cssStabilizerCode {C₁ C₂ : LinearCode (ZMod 2) ι} (h : C₂ ≤ C₁) :
    Module.finrank ℂ (cssStabilizerCode C₁ C₂) =
      2 ^ (Module.finrank (ZMod 2) C₁ - Module.finrank (ZMod 2) C₂) := by
  rw [cssStabilizerCode, Coding.finrank_cssStabilizerSubspace (by simpa using h), Nat.card_zmod,
    Submodule.euclideanDual_euclideanDual]

end CSSStabilizer

/-! ### CSS quantum distances and support weight characterization -/
section CSSDistance

variable {ι : Type*} [Fintype ι]

/-- Joint support weight `|supp(x) ∪ supp(z)|` of a pair `(x, z)` representing `X^x Z^z`. -/
def supportWeight (x z : ι → ZMod 2) : ℕ :=
  Coding.pauliWeight x z

/-- Definitional expansion of `QuantumCoding.supportWeight`. -/
theorem supportWeight_def (x z : ι → ZMod 2) :
    supportWeight x z = (Finset.univ.filter fun i ↦ x i ≠ 0 ∨ z i ≠ 0).card := by
  rw [supportWeight, Coding.pauliWeight_def, Coding.pauliSupport_def]

@[simp]
theorem supportWeight_zero_right (x : ι → ZMod 2) :
    supportWeight x 0 = hammingNorm x :=
  Coding.pauliWeight_zero_right x

@[simp]
theorem supportWeight_zero_left (z : ι → ZMod 2) :
    supportWeight 0 z = hammingNorm z :=
  Coding.pauliWeight_zero_left z

/-- The Hamming weight of the `X`-component is at most `supportWeight x z`. -/
theorem hammingNorm_left_le_supportWeight (x z : ι → ZMod 2) :
    hammingNorm x ≤ supportWeight x z :=
  Coding.hammingNorm_le_pauliWeight_left x z

/-- The Hamming weight of the `Z`-component is at most `supportWeight x z`. -/
theorem hammingNorm_right_le_supportWeight (x z : ι → ZMod 2) :
    hammingNorm z ≤ supportWeight x z :=
  Coding.hammingNorm_le_pauliWeight_right x z

/-- Extended-natural CSS `X`-distance: minimum weight in `C₁ \ C₂` (`⊤` if `C₁ ≤ C₂`). -/
noncomputable def cssDistX (C₁ C₂ : LinearCode (ZMod 2) ι) : ℕ∞ :=
  ((C₁ : Set (ι → ZMod 2)) \ C₂).hammingMinWeightENat

/-- Definitional expansion of `QuantumCoding.cssDistX`. -/
theorem cssDistX_def (C₁ C₂ : LinearCode (ZMod 2) ι) :
    cssDistX C₁ C₂ = sInf {d : ℕ∞ | ∃ x ∈ C₁, x ∉ C₂ ∧ (hammingNorm x : ℕ∞) = d} := by
  rw [cssDistX, Set.hammingMinWeightENat_def]
  congr 1; ext d; simp [and_assoc]

/-- Extended-natural CSS `Z`-distance: minimum weight in `C₂^⊥ \ C₁^⊥`. -/
noncomputable def cssDistZ (C₁ C₂ : LinearCode (ZMod 2) ι) : ℕ∞ :=
  cssDistX C₂.euclideanDual C₁.euclideanDual

/-- Definitional expansion of `QuantumCoding.cssDistZ`. -/
theorem cssDistZ_def (C₁ C₂ : LinearCode (ZMod 2) ι) :
    cssDistZ C₁ C₂ =
      sInf {d : ℕ∞ | ∃ z ∈ C₂.euclideanDual, z ∉ C₁.euclideanDual ∧ (hammingNorm z : ℕ∞) = d} :=
  cssDistX_def C₂.euclideanDual C₁.euclideanDual

/-- Extended-natural quantum CSS minimum distance `min(d_X, d_Z)`, backed by
`Coding.cssDistanceENat C₂ C₁`. -/
noncomputable def cssDistENat (C₁ C₂ : LinearCode (ZMod 2) ι) : ℕ∞ :=
  Coding.cssDistanceENat C₂ C₁

/-- Definitional expansion of `QuantumCoding.cssDistENat`. -/
theorem cssDistENat_def (C₁ C₂ : LinearCode (ZMod 2) ι) :
    cssDistENat C₁ C₂ = min (cssDistX C₁ C₂) (cssDistZ C₁ C₂) :=
  Coding.cssDistanceENat_def C₂ C₁

/-- Natural-number quantum CSS minimum distance (`0` when `cssDistENat C₁ C₂ = ⊤`). -/
noncomputable def cssDist (C₁ C₂ : LinearCode (ZMod 2) ι) : ℕ :=
  (cssDistENat C₁ C₂).toNat

/-- Definitional expansion of `QuantumCoding.cssDist`. -/
theorem cssDist_def (C₁ C₂ : LinearCode (ZMod 2) ι) :
    cssDist C₁ C₂ = (cssDistENat C₁ C₂).toNat := by rfl

/-- Every logical `X`-representative `x ∈ C₁ \ C₂` upper-bounds `cssDistX C₁ C₂`. -/
theorem cssDistX_le {C₁ C₂ : LinearCode (ZMod 2) ι} {x : ι → ZMod 2}
    (hx₁ : x ∈ C₁) (hx₂ : x ∉ C₂) :
    cssDistX C₁ C₂ ≤ hammingNorm x :=
  Set.hammingMinWeightENat_le (E := (C₁ : Set (ι → ZMod 2)) \ C₂) ⟨hx₁, hx₂⟩

/-- Every logical `Z`-representative `z ∈ C₂^⊥ \ C₁^⊥` upper-bounds `cssDistZ C₁ C₂`. -/
theorem cssDistZ_le {C₁ C₂ : LinearCode (ZMod 2) ι} {z : ι → ZMod 2}
    (hz₂ : z ∈ C₂.euclideanDual) (hz₁ : z ∉ C₁.euclideanDual) :
    cssDistZ C₁ C₂ ≤ hammingNorm z :=
  cssDistX_le hz₂ hz₁

theorem le_cssDistX_iff {C₁ C₂ : LinearCode (ZMod 2) ι} {d : ℕ∞} :
    d ≤ cssDistX C₁ C₂ ↔ ∀ x ∈ C₁, x ∉ C₂ → d ≤ hammingNorm x := by
  simp only [cssDistX, Set.le_hammingMinWeightENat_iff, Set.mem_sdiff, SetLike.mem_coe, and_imp]

theorem le_cssDistZ_iff {C₁ C₂ : LinearCode (ZMod 2) ι} {d : ℕ∞} :
    d ≤ cssDistZ C₁ C₂ ↔
      ∀ z ∈ C₂.euclideanDual, z ∉ C₁.euclideanDual → d ≤ hammingNorm z :=
  le_cssDistX_iff

theorem le_cssDistENat_iff {C₁ C₂ : LinearCode (ZMod 2) ι} {d : ℕ∞} :
    d ≤ cssDistENat C₁ C₂ ↔
      (∀ x ∈ C₁, x ∉ C₂ → d ≤ hammingNorm x) ∧
      (∀ z ∈ C₂.euclideanDual, z ∉ C₁.euclideanDual → d ≤ hammingNorm z) :=
  Coding.le_cssDistanceENat_iff

/-- Equivalence of `cssDistENat C₁ C₂` with the minimum support weight in
`N(S) \ S = (C₁ × C₂^⊥) \ (C₂ × C₁^⊥)`. -/
theorem cssDistENat_eq_supportWeight_sInf (C₁ C₂ : LinearCode (ZMod 2) ι) :
    cssDistENat C₁ C₂ = sInf {d : ℕ∞ | ∃ x z,
      x ∈ C₁ ∧ z ∈ C₂.euclideanDual ∧ ¬(x ∈ C₂ ∧ z ∈ C₁.euclideanDual) ∧
      (supportWeight x z : ℕ∞) = d} := by
  rw [cssDistENat]
  simp only [supportWeight]
  exact Coding.cssDistanceENat_eq_pauliWeight_sInf C₂ C₁

/-- Classical lower bound on `cssDistX`: `d(C₁) ≤ d_X`. -/
theorem hammingMinDistENat_le_cssDistX (C₁ C₂ : LinearCode (ZMod 2) ι) :
    Set.hammingMinDistENat (C₁ : Set (ι → ZMod 2)) ≤ cssDistX C₁ C₂ := by
  rw [le_cssDistX_iff]
  intro x hx₁ hx₂
  have hx0 : x ≠ 0 := by
    intro h0
    subst h0
    exact hx₂ C₂.zero_mem
  exact (Set.le_hammingMinDistENat_iff_hammingNorm).mp le_rfl x hx₁ hx0

/-- Classical lower bound on `cssDistZ`: `d(C₂^⊥) ≤ d_Z`. -/
theorem hammingMinDistENat_euclideanDual_le_cssDistZ (C₁ C₂ : LinearCode (ZMod 2) ι) :
    Set.hammingMinDistENat (C₂.euclideanDual : Set (ι → ZMod 2)) ≤ cssDistZ C₁ C₂ :=
  hammingMinDistENat_le_cssDistX C₂.euclideanDual C₁.euclideanDual

/-- Classical CSS minimum distance lower bound `min(d(C₁), d(C₂^⊥)) ≤ d(Q(C₁, C₂))`. -/
theorem min_hammingMinDistENat_le_cssDistENat (C₁ C₂ : LinearCode (ZMod 2) ι) :
    min (Set.hammingMinDistENat (C₁ : Set (ι → ZMod 2)))
        (Set.hammingMinDistENat (C₂.euclideanDual : Set (ι → ZMod 2))) ≤
      cssDistENat C₁ C₂ := by
  rw [cssDistENat_def]
  exact min_le_min (hammingMinDistENat_le_cssDistX C₁ C₂)
    (hammingMinDistENat_euclideanDual_le_cssDistZ C₁ C₂)

/-- When `C₂ < C₁`, `cssDistENat C₁ C₂` is finite and coerces from `cssDist C₁ C₂`. -/
theorem cssDistENat_lt_top_of_lt {C₁ C₂ : LinearCode (ZMod 2) ι} (h : C₂ < C₁) :
    cssDistENat C₁ C₂ < ⊤ :=
  Coding.cssDistanceENat_lt_top_of_lt h

/-- When `C₂ < C₁`, the coercion of `cssDist C₁ C₂` to `ℕ∞` equals `cssDistENat C₁ C₂`. -/
theorem coe_cssDist_of_lt {C₁ C₂ : LinearCode (ZMod 2) ι} (h : C₂ < C₁) :
    (cssDist C₁ C₂ : ℕ∞) = cssDistENat C₁ C₂ :=
  ENat.natCast_toNat (cssDistENat_lt_top_of_lt h).ne

/-- Exact `cssDist` upper bound from any logical `X`-error `x ∈ C₁ \ C₂` when `C₂ < C₁`. -/
theorem cssDist_le_hammingNorm_left {C₁ C₂ : LinearCode (ZMod 2) ι} (h : C₂ < C₁)
    {x : ι → ZMod 2} (hx₁ : x ∈ C₁) (hx₂ : x ∉ C₂) :
    cssDist C₁ C₂ ≤ hammingNorm x := by
  rw [← Nat.cast_le (α := ℕ∞), coe_cssDist_of_lt h, cssDistENat_def]
  exact le_trans (min_le_left _ _) (cssDistX_le hx₁ hx₂)

/-- Exact `cssDist` upper bound from any logical `Z`-error `z ∈ C₂^⊥ \ C₁^⊥` when `C₂ < C₁`. -/
theorem cssDist_le_hammingNorm_right {C₁ C₂ : LinearCode (ZMod 2) ι} (h : C₂ < C₁)
    {z : ι → ZMod 2} (hz₂ : z ∈ C₂.euclideanDual) (hz₁ : z ∉ C₁.euclideanDual) :
    cssDist C₁ C₂ ≤ hammingNorm z := by
  rw [← Nat.cast_le (α := ℕ∞), coe_cssDist_of_lt h, cssDistENat_def]
  exact le_trans (min_le_right _ _) (cssDistZ_le hz₂ hz₁)

end CSSDistance

/-! ### Binary CSS-T pairs and poset -/
section CSSTPairs

variable {ι : Type*} [Fintype ι]

/-- A pair `(C₁, C₂)` of binary linear codes is a *CSS-T pair* when `C₂ ≤ C₁` and
`C₂ ≤ (C₁^{⋆ 2})^⊥` (equivalently `C₂ ≤ Hull_{C₁^{⋆ 2}}(C₁)`). -/
def IsCSSTPair (C₁ C₂ : LinearCode (ZMod 2) ι) : Prop :=
  C₂ ≤ C₁ ∧ C₂ ≤ C₁.schurSquare.euclideanDual

/-- Definitional expansion of `QuantumCoding.IsCSSTPair`. -/
theorem isCSSTPair_def (C₁ C₂ : LinearCode (ZMod 2) ι) :
    IsCSSTPair C₁ C₂ = (C₂ ≤ C₁ ∧ C₂ ≤ C₁.schurSquare.euclideanDual) := by rfl

/-- Characterization of binary CSS-T pairs via the relative hull `Hull_{C₁^{⋆ 2}}(C₁)`. -/
@[simp]
theorem isCSSTPair_iff_le_relativeHull {C₁ C₂ : LinearCode (ZMod 2) ι} :
    IsCSSTPair C₁ C₂ ↔ C₂ ≤ C₁.relativeHull C₁.schurSquare := by
  rw [isCSSTPair_def, relativeHull_def, le_inf_iff]

/-- In a binary CSS-T pair `(C₁, C₂)`, one always has `C₁ ≤ C₂^⊥`. -/
theorem IsCSSTPair.le_euclideanDual {C₁ C₂ : LinearCode (ZMod 2) ι}
    (h : IsCSSTPair C₁ C₂) : C₁ ≤ C₂.euclideanDual := by
  calc
    C₁ ≤ C₁.schurSquare := le_schurSquare_of_zmod_two C₁
    _ = C₁.schurSquare.euclideanDual.euclideanDual := (euclideanDual_euclideanDual _).symm
    _ ≤ C₂.euclideanDual := euclideanDual_antitone h.2

/-- CSS-T `X`-distance bound: `d(C₂^⊥) ≤ d_X(Q(C₁, C₂))`. -/
theorem cssDistX_ge_of_isCSSTPair {C₁ C₂ : LinearCode (ZMod 2) ι} (h : IsCSSTPair C₁ C₂) :
    Set.hammingMinDistENat (C₂.euclideanDual : Set (ι → ZMod 2)) ≤ cssDistX C₁ C₂ := by
  calc
    Set.hammingMinDistENat (C₂.euclideanDual : Set (ι → ZMod 2))
        ≤ Set.hammingMinDistENat (C₁ : Set (ι → ZMod 2)) :=
          Set.hammingMinDistENat_antitone h.le_euclideanDual
    _ ≤ cssDistX C₁ C₂ := hammingMinDistENat_le_cssDistX C₁ C₂

/-- Extended-natural CSS-T minimum distance lower bound:
if `(C₁, C₂)` is a binary CSS-T pair, then `d_∞(C₂^⊥) ≤ d_∞(Q(C₁, C₂))`. -/
theorem cssDistENat_ge_of_isCSSTPair {C₁ C₂ : LinearCode (ZMod 2) ι} (h : IsCSSTPair C₁ C₂) :
    Set.hammingMinDistENat (C₂.euclideanDual : Set (ι → ZMod 2)) ≤ cssDistENat C₁ C₂ := by
  rw [cssDistENat_def]
  exact le_min (cssDistX_ge_of_isCSSTPair h) (hammingMinDistENat_euclideanDual_le_cssDistZ C₁ C₂)

/-- Natural-number CSS-T minimum distance lower bound for nondegenerate dimension `C₂ < C₁`:
`d(C₂^⊥) ≤ cssDist C₁ C₂`. -/
theorem cssDist_ge_of_isCSSTPair {C₁ C₂ : LinearCode (ZMod 2) ι}
    (h : IsCSSTPair C₁ C₂) (hlt : C₂ < C₁) :
    Set.hammingMinDist (C₂.euclideanDual : Set (ι → ZMod 2)) ≤ cssDist C₁ C₂ := by
  by_cases hbot : C₂.euclideanDual = ⊥
  · simp [hbot]
  · have hnt : (C₂.euclideanDual : Set (ι → ZMod 2)).Nontrivial :=
      Set.nontrivial_coe_sort.mp (Submodule.nontrivial_iff_ne_bot.mpr hbot)
    have hle := cssDistENat_ge_of_isCSSTPair h
    rw [Set.hammingMinDistENat_eq_coe hnt, ← coe_cssDist_of_lt hlt] at hle
    exact Nat.cast_le.mp hle

/-- A binary CSS-T pair `(C₁, C₂)` is maximal in its second component iff
`C₂ = Hull_{C₁^{⋆ 2}}(C₁)`. -/
theorem IsCSSTPair.maximal_second_iff {C₁ C₂ : LinearCode (ZMod 2) ι}
    (h : IsCSSTPair C₁ C₂) :
    (∀ C₂', IsCSSTPair C₁ C₂' → C₂ ≤ C₂' → C₂ = C₂') ↔
      C₂ = C₁.relativeHull C₁.schurSquare := by
  constructor
  · intro hmax
    have hrel : IsCSSTPair C₁ (C₁.relativeHull C₁.schurSquare) :=
      isCSSTPair_iff_le_relativeHull.mpr le_rfl
    exact hmax _ hrel (isCSSTPair_iff_le_relativeHull.mp h)
  · rintro rfl C₂' h' hle
    exact le_antisymm hle (isCSSTPair_iff_le_relativeHull.mp h')

end CSSTPairs

/-- Bundled binary CSS-T pair `(C₁, C₂)` forming the CSS-T poset ordered componentwise. -/
@[ext]
structure CSSTPair (ι : Type*) [Fintype ι] where
  /-- Outer binary code `C₁`. -/
  code₁ : LinearCode (ZMod 2) ι
  /-- Inner binary code `C₂ ≤ C₁ ∩ (C₁^{⋆ 2})^⊥`. -/
  code₂ : LinearCode (ZMod 2) ι
  /-- Witness that `(code₁, code₂)` is a binary CSS-T pair. -/
  isCSST : IsCSSTPair code₁ code₂

section CSSTPoset

variable {ι : Type*} [Fintype ι]

/-- Entrywise partial order on binary CSS-T pairs: `(C₁, C₂) ≤ (C₁', C₂')` iff
`C₁ ≤ C₁'` and `C₂ ≤ C₂'`. -/
instance instPartialOrderCSSTPair : PartialOrder (CSSTPair ι) where
  le P Q := P.code₁ ≤ Q.code₁ ∧ P.code₂ ≤ Q.code₂
  le_refl P := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ hPQ hQR := ⟨le_trans hPQ.1 hQR.1, le_trans hPQ.2 hQR.2⟩
  le_antisymm _ _ hPQ hQP :=
    CSSTPair.ext (le_antisymm hPQ.1 hQP.1) (le_antisymm hPQ.2 hQP.2)

/-- Characterization of `≤` on `CSSTPair`. -/
@[simp]
theorem CSSTPair.le_iff (P Q : CSSTPair ι) :
    P ≤ Q ↔ P.code₁ ≤ Q.code₁ ∧ P.code₂ ≤ Q.code₂ := by rfl

/-- Characterization of `<` on `CSSTPair`. -/
theorem CSSTPair.lt_iff (P Q : CSSTPair ι) :
    P < Q ↔ P.code₁ ≤ Q.code₁ ∧ P.code₂ ≤ Q.code₂ ∧ (P.code₁ ≠ Q.code₁ ∨ P.code₂ ≠ Q.code₂) := by
  rw [lt_iff_le_and_ne]
  constructor
  · rintro ⟨⟨h1, h2⟩, hne⟩
    refine ⟨h1, h2, ?_⟩
    by_contra hboth
    push Not at hboth
    exact hne (CSSTPair.ext hboth.1 hboth.2)
  · rintro ⟨h1, h2, hne⟩
    refine ⟨⟨h1, h2⟩, fun heq ↦ ?_⟩
    subst heq
    rcases hne with h | h <;> exact h rfl

/-- A CSS-T pair `P` is maximal in the second component if no CSS-T pair `(P.code₁, C₂')`
strictly enlarges `P.code₂`. -/
def CSSTPair.IsMaxSecond (P : CSSTPair ι) : Prop :=
  ∀ Q : CSSTPair ι, Q.code₁ = P.code₁ → P ≤ Q → P = Q

/-- Characterization of maximality in the second component of the CSS-T poset. -/
theorem CSSTPair.isMaxSecond_iff (P : CSSTPair ι) :
    P.IsMaxSecond ↔ P.code₂ = P.code₁.relativeHull P.code₁.schurSquare := by
  rw [CSSTPair.IsMaxSecond, ← P.isCSST.maximal_second_iff]
  constructor
  · intro h C₂' hcsst hle
    have heq := h ⟨P.code₁, C₂', hcsst⟩ rfl ((P.le_iff _).mpr ⟨le_rfl, hle⟩)
    exact congrArg CSSTPair.code₂ heq
  · rintro h Q hQ1 ⟨_, hle2⟩
    have hq2 : P.code₂ = Q.code₂ := h Q.code₂ (hQ1 ▸ Q.isCSST) hle2
    exact CSSTPair.ext hQ1.symm hq2

/-! ### Non-degenerate `[[8, 3, 2]]` CSS-T witness -/

private lemma dotProduct_fin8 (x y : Fin 8 → ZMod 2) :
    x ⬝ᵥ y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 +
      x 4 * y 4 + x 5 * y 5 + x 6 * y 6 + x 7 * y 7 := by
  rw [dotProduct, Fin.sum_univ_eight]

private lemma hammingNorm_fin8 (x : Fin 8 → ZMod 2) :
    hammingNorm x =
      (if x 0 = 0 then 0 else 1) + (if x 1 = 0 then 0 else 1) +
      (if x 2 = 0 then 0 else 1) + (if x 3 = 0 then 0 else 1) +
      (if x 4 = 0 then 0 else 1) + (if x 5 = 0 then 0 else 1) +
      (if x 6 = 0 then 0 else 1) + (if x 7 = 0 then 0 else 1) := by
  simp only [hammingNorm, Finset.card_filter, Fin.sum_univ_eight]
  simp only [ite_not, add_assoc]

private def rm13Vecs : Fin 4 → (Fin 8 → ZMod 2) :=
  ![ ![1, 1, 1, 1, 1, 1, 1, 1],
     ![0, 0, 0, 0, 1, 1, 1, 1],
     ![0, 0, 1, 1, 0, 0, 1, 1],
     ![0, 1, 0, 1, 0, 1, 0, 1] ]

private def rm13Code : LinearCode (ZMod 2) (Fin 8) :=
  Submodule.span (ZMod 2) (Set.range rm13Vecs)

private def rep8Code : LinearCode (ZMod 2) (Fin 8) :=
  Submodule.span (ZMod 2) {rm13Vecs 0}

private lemma rm13_span_elim :
    ∀ a0 a1 a2 a3 : ZMod 2,
      (rm13Vecs 1 * rm13Vecs 2) ⬝ᵥ
        (a0 • rm13Vecs 0 + a1 • rm13Vecs 1 + a2 • rm13Vecs 2 + a3 • rm13Vecs 3) = 0 →
      (rm13Vecs 1 * rm13Vecs 3) ⬝ᵥ
        (a0 • rm13Vecs 0 + a1 • rm13Vecs 1 + a2 • rm13Vecs 2 + a3 • rm13Vecs 3) = 0 →
      (rm13Vecs 2 * rm13Vecs 3) ⬝ᵥ
        (a0 • rm13Vecs 0 + a1 • rm13Vecs 1 + a2 • rm13Vecs 2 + a3 • rm13Vecs 3) = 0 →
      a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
  decide

/-- Concrete `[[8, 3, 2]]` CSS-T witness `(RM(1,3), Span{1})` verifying joint consistency of
`IsCSSTPair`, `finrank_cssStabilizerCode`, `cssDist`, and `CSSTPair.IsMaxSecond`. -/
theorem witness_eight_three_two_csst :
    ∃ P : CSSTPair (Fin 8),
      Module.finrank ℂ (cssStabilizerCode P.code₁ P.code₂) = 2 ^ 3 ∧
      cssDist P.code₁ P.code₂ = 2 ∧
      P.IsMaxSecond := by
  have hCSST : IsCSSTPair rm13Code rep8Code := by
    rw [isCSSTPair_def]
    refine ⟨Submodule.span_mono (by simp), ?_⟩
    rw [rep8Code, Submodule.span_le]
    rintro _ rfl
    rw [SetLike.mem_coe, rm13Code, Submodule.schurSquare_span, Submodule.mem_euclideanDual_span]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    fin_cases i <;> fin_cases j <;>
      dsimp only [rm13Vecs] <;> decide
  let P : CSSTPair (Fin 8) := ⟨rm13Code, rep8Code, hCSST⟩
  have hlt : P.code₂ < P.code₁ := by
    rw [lt_iff_le_not_ge]
    refine ⟨hCSST.1, ?_⟩
    intro hle
    have hmem : rm13Vecs 1 ∈ rep8Code := hle (Submodule.subset_span ⟨1, rfl⟩)
    rw [rep8Code, Submodule.mem_span_singleton] at hmem
    obtain ⟨a, ha⟩ := hmem
    have h0 : a * rm13Vecs 0 0 = rm13Vecs 1 0 := by simpa using congrFun ha 0
    have h4 : a * rm13Vecs 0 4 = rm13Vecs 1 4 := by simpa using congrFun ha 4
    have h0' : a = 0 := by simpa [rm13Vecs] using h0
    have h4' : a = 1 := by simpa [rm13Vecs] using h4
    exact absurd (h0'.symm.trans h4') (by decide)
  have hk2 : Module.finrank (ZMod 2) rep8Code = 1 := by
    have hnz : rm13Vecs 0 ≠ 0 := by
      intro h0
      have h00 := congrFun h0 0
      simp [rm13Vecs] at h00
    rw [rep8Code, finrank_span_singleton hnz]
  have hk1 : Module.finrank (ZMod 2) rm13Code = 4 := by
    have hli : LinearIndependent (ZMod 2) rm13Vecs := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h0 : c 0 = 0 := by
        simpa [Fin.sum_univ_four, rm13Vecs] using congrFun hc 0
      have h1 : c 0 + c 3 = 0 := by
        simpa [Fin.sum_univ_four, rm13Vecs] using congrFun hc 1
      have h2 : c 0 + c 2 = 0 := by
        simpa [Fin.sum_univ_four, rm13Vecs] using congrFun hc 2
      have h4 : c 0 + c 1 = 0 := by
        simpa [Fin.sum_univ_four, rm13Vecs] using congrFun hc 4
      fin_cases i
      · exact h0
      · simpa [h0] using h4
      · simpa [h0] using h2
      · simpa [h0] using h1
    rw [rm13Code, finrank_span_eq_card hli, Fintype.card_fin]
  have hfin : Module.finrank ℂ (cssStabilizerCode P.code₁ P.code₂) = 2 ^ 3 := by
    rw [finrank_cssStabilizerCode hCSST.1, hk1, hk2]
  have hwt_dual : ∀ z ∈ rep8Code.euclideanDual, z ≠ 0 → 2 ≤ hammingNorm z := by
    intro z hz hz0
    have hone : (1 : Fin 8 → ZMod 2) ∈ rep8Code := by
      rw [rep8Code, Submodule.mem_span_singleton]
      refine ⟨1, ?_⟩
      ext i
      fin_cases i <;> rfl
    have heven_code : BinaryCode.IsEven rep8Code.euclideanDual :=
      BinaryCode.isEven_iff_one_mem_euclideanDual.mpr
        (by simpa [euclideanDual_euclideanDual] using hone)
    have heven : Even (hammingNorm z) := BinaryCode.isEven_iff.mp heven_code z hz
    have hpos : 0 < hammingNorm z := hammingNorm_pos_iff.mpr hz0
    obtain ⟨m, hm⟩ := heven
    omega
  have hd_ge : 2 ≤ cssDist P.code₁ P.code₂ := by
    have h1 := cssDistENat_ge_of_isCSSTPair hCSST
    rw [← coe_cssDist_of_lt hlt] at h1
    have h2 : (2 : ℕ∞) ≤ Set.hammingMinDistENat (rep8Code.euclideanDual : Set (Fin 8 → ZMod 2)) :=
      (Set.le_hammingMinDistENat_iff_hammingNorm).mpr (fun z hz hz0 ↦ by
        exact_mod_cast hwt_dual z hz hz0)
    exact Nat.cast_le.mp (le_trans h2 h1)
  have hd_le : cssDist P.code₁ P.code₂ ≤ 2 := by
    let z0 : Fin 8 → ZMod 2 := ![1, 1, 0, 0, 0, 0, 0, 0]
    have hz0_2 : z0 ∈ rep8Code.euclideanDual := by
      rw [rep8Code, Submodule.mem_euclideanDual_span]
      rintro _ rfl
      rw [dotProduct_fin8]
      dsimp only [z0, rm13Vecs]
      decide
    have hz0_1 : z0 ∉ rm13Code.euclideanDual := by
      rw [rm13Code, Submodule.mem_euclideanDual_span]
      intro hmem
      have h3 := hmem (Set.mem_range_self 3)
      rw [dotProduct_fin8] at h3
      simp [z0, rm13Vecs] at h3
    have hwtz0 : hammingNorm z0 = 2 := by
      simp [z0, hammingNorm_fin8]
    exact le_trans (cssDist_le_hammingNorm_right hlt hz0_2 hz0_1) (le_of_eq hwtz0)
  have hmax : P.IsMaxSecond := by
    rw [CSSTPair.isMaxSecond_iff]
    apply le_antisymm (isCSSTPair_iff_le_relativeHull.mp hCSST)
    intro x hx
    rw [Submodule.mem_relativeHull, rm13Code, Submodule.schurSquare_span,
      Submodule.mem_euclideanDual_span] at hx
    rcases hx with ⟨hx1, hx2⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hx1
    obtain ⟨c, rfl⟩ := hx1
    have h12 : (rm13Vecs 1 * rm13Vecs 2) ⬝ᵥ
        (c 0 • rm13Vecs 0 + c 1 • rm13Vecs 1 + c 2 • rm13Vecs 2 + c 3 • rm13Vecs 3) = 0 := by
      simpa [Fin.sum_univ_four, add_assoc] using
        hx2 ⟨rm13Vecs 1, ⟨1, rfl⟩, rm13Vecs 2, ⟨2, rfl⟩, rfl⟩
    have h13 : (rm13Vecs 1 * rm13Vecs 3) ⬝ᵥ
        (c 0 • rm13Vecs 0 + c 1 • rm13Vecs 1 + c 2 • rm13Vecs 2 + c 3 • rm13Vecs 3) = 0 := by
      simpa [Fin.sum_univ_four, add_assoc] using
        hx2 ⟨rm13Vecs 1, ⟨1, rfl⟩, rm13Vecs 3, ⟨3, rfl⟩, rfl⟩
    have h23 : (rm13Vecs 2 * rm13Vecs 3) ⬝ᵥ
        (c 0 • rm13Vecs 0 + c 1 • rm13Vecs 1 + c 2 • rm13Vecs 2 + c 3 • rm13Vecs 3) = 0 := by
      simpa [Fin.sum_univ_four, add_assoc] using
        hx2 ⟨rm13Vecs 2, ⟨2, rfl⟩, rm13Vecs 3, ⟨3, rfl⟩, rfl⟩
    obtain ⟨hc1, hc2, hc3⟩ := rm13_span_elim (c 0) (c 1) (c 2) (c 3) h12 h13 h23
    rw [rep8Code, Submodule.mem_span_singleton]
    refine ⟨c 0, ?_⟩
    simp [Fin.sum_univ_four, hc1, hc2, hc3]
  exact ⟨P, hfin, le_antisymm hd_le hd_ge, hmax⟩

end CSSTPoset

end QuantumCoding
