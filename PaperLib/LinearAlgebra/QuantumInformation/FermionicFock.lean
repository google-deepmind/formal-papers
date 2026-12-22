module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Finset.Card

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Finite-Dimensional Fermionic Fock Space, CAR Operators, and Wick's Theorem

This module constructs the finite-dimensional fermionic Fock space
`FermionicFock ι := EuclideanSpace ℂ (Finset ι)` over a finite linearly ordered single-particle
index set `ι`, together with the canonical creation and annihilation operators satisfying the
canonical anticommutation relations (CAR), the particle number operator, orbital ladder operators,
Slater determinants, the one-body reduced density matrix (1-RDM), two-body Wick's theorem, and the
characterization of Slater-determinant 1-RDMs as Hermitian idempotent matrices.

## Main declarations

- `QuantumInformation.FermionicFock`: the Hilbert space `EuclideanSpace ℂ (Finset ι)`.
- `QuantumInformation.fockBasis`, `QuantumInformation.fockVacuum`: occupation-number basis vectors
  and the vacuum state.
- `QuantumInformation.fermionCreate`, `QuantumInformation.fermionAnnihilate`,
  `QuantumInformation.fermionNumber`: fermionic creation, annihilation, and number operators.
- `QuantumInformation.fermionCreate_anticomm`, `QuantumInformation.fermionAnnihilate_anticomm`,
  `QuantumInformation.fermionCreate_annihilate_anticomm`: the canonical anticommutation relations.
- `QuantumInformation.orbitalCreate`, `QuantumInformation.orbitalAnnihilate`,
  `QuantumInformation.slaterDet`: orbital creation/annihilation operators and Slater determinants.
- `QuantumInformation.oneRDM`, `QuantumInformation.oneRDM_slaterDet`: the one-body reduced density
  matrix of a Fock state and its projection formula for orthonormal Slater determinants.
- `QuantumInformation.wick_slaterDet`: two-body Wick's theorem for Slater determinants.
- `QuantumInformation.quadratic_expectation_slaterDet`: exact expectation value of
  `ρ_A ∘ ρ_B` on a Slater determinant in terms of its 1-RDM.
- `QuantumInformation.exists_slaterDet_oneRDM_eq`: every Hermitian idempotent matrix of trace `r`
  is realized as the 1-RDM of an orthonormal `r`-particle Slater determinant.

## References

* Kevin D. Stubbs, Simon Becker, Lin Lin, *On the Hartree-Fock Ground State Manifold in Magic
  Angle Twisted Graphene Systems*, arXiv:2403.19890 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix BigOperators

namespace QuantumInformation

universe u

/-- The fermionic Fock space over a mode index type `ι`, realized as the
complex Euclidean space indexed by finite occupation sets `Finset ι`. -/
abbrev FermionicFock (ι : Type u) : Type u :=
  EuclideanSpace ℂ (Finset ι)

section FermionSign

variable {ι : Type u} [LinearOrder ι]

/-- Jordan-Wigner parity sign `(-1)^{|{x ∈ S | x < a}|}` associated with inserting or removing
mode `a` from occupation set `S`. -/
def fermionSign (S : Finset ι) (a : ι) : ℂ :=
  (-1 : ℂ) ^ (S.filter (· < a)).card

lemma fermionSign_def (S : Finset ι) (a : ι) :
    fermionSign S a = (-1 : ℂ) ^ (S.filter (· < a)).card := by rfl

@[simp]
lemma star_fermionSign (S : Finset ι) (a : ι) :
    star (fermionSign S a) = fermionSign S a := by
  simp [fermionSign_def]

@[simp]
lemma fermionSign_mul_self (S : Finset ι) (a : ι) :
    fermionSign S a * fermionSign S a = 1 := by
  rw [fermionSign_def, ← mul_pow]
  simp

lemma fermionSign_empty (a : ι) : fermionSign (∅ : Finset ι) a = 1 := by
  simp [fermionSign_def]

private lemma filter_lt_insert_of_lt (S : Finset ι) {a b : ι} (hab : a < b) :
    (insert a S).filter (· < b) = insert a (S.filter (· < b)) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hx, hxb⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hx, hxb⟩
  · rintro (rfl | ⟨hx, hxb⟩)
    · exact ⟨Or.inl rfl, hab⟩
    · exact ⟨Or.inr hx, hxb⟩

private lemma filter_lt_insert_of_ge (S : Finset ι) {a b : ι} (hba : b ≤ a) :
    (insert a S).filter (· < b) = S.filter (· < b) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hx, hxb⟩
    · exact absurd hxb (not_lt.mpr hba)
    · exact ⟨hx, hxb⟩
  · rintro ⟨hx, hxb⟩
    exact ⟨Or.inr hx, hxb⟩

private lemma filter_lt_erase (S : Finset ι) (a b : ι) :
    (S.erase a).filter (· < b) = (S.filter (· < b)).erase a := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  tauto

private lemma filter_lt_erase_of_ge (S : Finset ι) {a b : ι} (hba : b ≤ a) :
    (S.erase a).filter (· < b) = S.filter (· < b) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hx⟩, hxb⟩
    exact ⟨hx, hxb⟩
  · rintro ⟨hx, hxb⟩
    exact ⟨⟨ne_of_lt (lt_of_lt_of_le hxb hba), hx⟩, hxb⟩

lemma fermionSign_insert_of_lt {S : Finset ι} {a b : ι} (ha : a ∉ S) (hab : a < b) :
    fermionSign (insert a S) b = -fermionSign S b := by
  rw [fermionSign_def, fermionSign_def, filter_lt_insert_of_lt S hab,
    Finset.card_insert_of_notMem (by simp [ha]), pow_succ]
  ring

lemma fermionSign_insert_of_ge (S : Finset ι) {a b : ι} (hba : b ≤ a) :
    fermionSign (insert a S) b = fermionSign S b := by
  rw [fermionSign_def, fermionSign_def, filter_lt_insert_of_ge S hba]

lemma fermionSign_erase_self (S : Finset ι) (a : ι) :
    fermionSign (S.erase a) a = fermionSign S a := by
  rw [fermionSign_def, fermionSign_def, filter_lt_erase_of_ge S le_rfl]

lemma fermionSign_erase_of_lt {S : Finset ι} {a b : ι} (ha : a ∈ S) (hab : a < b) :
    fermionSign (S.erase a) b = -fermionSign S b := by
  have hmem : a ∈ S.filter (· < b) := Finset.mem_filter.mpr ⟨ha, hab⟩
  have hcard := Finset.card_erase_add_one hmem
  rw [fermionSign_def, fermionSign_def, filter_lt_erase S a b, ← hcard, pow_succ]
  ring

lemma fermionSign_erase_of_ge (S : Finset ι) {a b : ι} (hba : b ≤ a) :
    fermionSign (S.erase a) b = fermionSign S b := by
  rw [fermionSign_def, fermionSign_def, filter_lt_erase_of_ge S hba]

end FermionSign

section FockBasisDef

variable {ι : Type u} [DecidableEq ι]

/-- The occupation-number basis vector `|S⟩` in `FermionicFock ι`. -/
noncomputable def fockBasis (S : Finset ι) : FermionicFock ι :=
  EuclideanSpace.single S (1 : ℂ)

lemma fockBasis_def (S : Finset ι) :
    fockBasis S = EuclideanSpace.single S (1 : ℂ) := by rfl

/-- The vacuum state `|∅⟩` in `FermionicFock ι`. -/
noncomputable def fockVacuum : FermionicFock ι :=
  fockBasis (∅ : Finset ι)

lemma fockVacuum_def : (fockVacuum : FermionicFock ι) = fockBasis ∅ := by rfl

end FockBasisDef

section BasisAndCAR

variable {ι : Type u} [Fintype ι] [LinearOrder ι]

lemma fockBasis_eq_basisFun (S : Finset ι) :
    fockBasis S = EuclideanSpace.basisFun (Finset ι) ℂ S := by
  rw [fockBasis_def, EuclideanSpace.basisFun_apply]

@[simp]
lemma inner_fockBasis (S T : Finset ι) :
    ⟪fockBasis S, fockBasis T⟫_ℂ = if S = T then 1 else 0 := by
  rw [fockBasis_def, fockBasis_def, EuclideanSpace.inner_single_left, PiLp.single_apply]
  simp

@[simp]
lemma norm_fockBasis (S : Finset ι) : ‖fockBasis S‖ = 1 := by
  rw [fockBasis_def, PiLp.norm_single, norm_one]

@[simp]
lemma norm_fockVacuum : ‖(fockVacuum : FermionicFock ι)‖ = 1 :=
  norm_fockBasis ∅

/-- The fermionic creation operator `c†_a` on `FermionicFock ι`. -/
noncomputable def fermionCreate (a : ι) : FermionicFock ι →ₗ[ℂ] FermionicFock ι :=
  (EuclideanSpace.basisFun (Finset ι) ℂ).toBasis.constr ℂ fun S ↦
    if a ∈ S then 0 else fermionSign S a • fockBasis (insert a S)

lemma fermionCreate_def (a : ι) :
    fermionCreate a = (EuclideanSpace.basisFun (Finset ι) ℂ).toBasis.constr ℂ fun S ↦
      if a ∈ S then 0 else fermionSign S a • fockBasis (insert a S) := by rfl

@[simp]
lemma fermionCreate_fockBasis (a : ι) (S : Finset ι) :
    fermionCreate a (fockBasis S) =
      if a ∈ S then 0 else fermionSign S a • fockBasis (insert a S) := by
  rw [fermionCreate_def, fockBasis_eq_basisFun]
  exact Module.Basis.constr_basis _ _ _ S

/-- The fermionic annihilation operator `c_a` on `FermionicFock ι`. -/
noncomputable def fermionAnnihilate (a : ι) : FermionicFock ι →ₗ[ℂ] FermionicFock ι :=
  (EuclideanSpace.basisFun (Finset ι) ℂ).toBasis.constr ℂ fun S ↦
    if a ∈ S then fermionSign S a • fockBasis (S.erase a) else 0

lemma fermionAnnihilate_def (a : ι) :
    fermionAnnihilate a = (EuclideanSpace.basisFun (Finset ι) ℂ).toBasis.constr ℂ fun S ↦
      if a ∈ S then fermionSign S a • fockBasis (S.erase a) else 0 := by rfl

@[simp]
lemma fermionAnnihilate_fockBasis (a : ι) (S : Finset ι) :
    fermionAnnihilate a (fockBasis S) =
      if a ∈ S then fermionSign S a • fockBasis (S.erase a) else 0 := by
  rw [fermionAnnihilate_def, fockBasis_eq_basisFun]
  exact Module.Basis.constr_basis _ _ _ S

@[simp]
lemma fermionAnnihilate_fockVacuum (a : ι) :
    fermionAnnihilate a fockVacuum = 0 := by
  rw [fockVacuum_def, fermionAnnihilate_fockBasis]
  simp

omit [Fintype ι] [LinearOrder ι] in
private lemma fockBasis_ext [Finite ι] [DecidableEq ι]
    {T₁ T₂ : FermionicFock ι →ₗ[ℂ] FermionicFock ι}
    (h : ∀ S : Finset ι, T₁ (fockBasis S) = T₂ (fockBasis S)) : T₁ = T₂ := by
  have := Fintype.ofFinite ι
  apply (EuclideanSpace.basisFun (Finset ι) ℂ).toBasis.ext
  intro S
  simpa [fockBasis_def, EuclideanSpace.basisFun_apply] using h S

/-- The annihilation operator `c_a` is the Hilbert-space adjoint of the creation operator
`c†_a`. -/
theorem adjoint_fermionCreate (a : ι) :
    LinearMap.adjoint (fermionCreate a) = fermionAnnihilate a := by
  symm
  rw [LinearMap.eq_adjoint_iff_basis (EuclideanSpace.basisFun (Finset ι) ℂ).toBasis
    (EuclideanSpace.basisFun (Finset ι) ℂ).toBasis]
  intro S T
  simp only [OrthonormalBasis.coe_toBasis, ← fockBasis_eq_basisFun,
    fermionAnnihilate_fockBasis, fermionCreate_fockBasis]
  by_cases hS : a ∈ S <;> by_cases hT : a ∈ T
  · simp [hS, hT, inner_smul_left, inner_fockBasis,
      show S.erase a ≠ T from fun h ↦ Finset.notMem_erase a S (h.symm ▸ hT)]
  · simp only [hS, hT, ↓reduceIte, inner_smul_left, inner_smul_right, inner_fockBasis]
    have hconj : starRingEnd ℂ (fermionSign S a) = fermionSign S a := star_fermionSign S a
    rw [hconj]
    by_cases hEq : S.erase a = T
    · have hST : S = insert a T := by rw [← hEq, Finset.insert_erase hS]
      simp [hST, hT, fermionSign_insert_of_ge T le_rfl]
    · have hne : S ≠ insert a T := fun h ↦ hEq (by rw [h, Finset.erase_insert hT])
      simp [hEq, hne]
  · simp [hS, hT]
  · simp [hS, hT, inner_smul_right, inner_fockBasis,
      show S ≠ insert a T from fun h ↦ hS (h ▸ Finset.mem_insert_self a T)]

/-- The creation operator `c†_a` is the Hilbert-space adjoint of the annihilation operator
`c_a`. -/
@[simp]
theorem adjoint_fermionAnnihilate (a : ι) :
    LinearMap.adjoint (fermionAnnihilate a) = fermionCreate a := by
  rw [← adjoint_fermionCreate a, LinearMap.adjoint_adjoint]

/-- Creation operators anticommute: `c†_a c†_b + c†_b c†_a = 0`. -/
theorem fermionCreate_anticomm (a b : ι) :
    fermionCreate a ∘ₗ fermionCreate b + fermionCreate b ∘ₗ fermionCreate a = 0 := by
  apply fockBasis_ext
  intro S
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
    fermionCreate_fockBasis]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]
  · rcases lt_trichotomy a b with hab | rfl | hba
    · have hne : a ≠ b := ne_of_lt hab
      simp only [ha, hb, ↓reduceIte, map_smul, fermionCreate_fockBasis,
        Finset.mem_insert, hne, hne.symm, false_or, smul_smul]
      rw [Finset.insert_comm a b S, fermionSign_insert_of_lt ha hab,
        fermionSign_insert_of_ge S hab.le, ← add_smul]
      convert zero_smul ℂ (fockBasis (insert b (insert a S))) using 2
      ring
    · simp [ha]
    · have hne : a ≠ b := ne_of_gt hba
      simp only [ha, hb, ↓reduceIte, map_smul, fermionCreate_fockBasis,
        Finset.mem_insert, hne, hne.symm, false_or, smul_smul]
      rw [Finset.insert_comm a b S, fermionSign_insert_of_lt hb hba,
        fermionSign_insert_of_ge S hba.le, ← add_smul]
      convert zero_smul ℂ (fockBasis (insert b (insert a S))) using 2
      ring

/-- Creation operators square to zero: `c†_a c†_a = 0`. -/
@[simp]
theorem fermionCreate_comp_self (a : ι) :
    fermionCreate a ∘ₗ fermionCreate a = 0 := by
  apply fockBasis_ext
  intro S
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, fermionCreate_fockBasis]
  by_cases ha : a ∈ S <;> simp [ha]

/-- Annihilation operators anticommute: `c_a c_b + c_b c_a = 0`. -/
theorem fermionAnnihilate_anticomm (a b : ι) :
    fermionAnnihilate a ∘ₗ fermionAnnihilate b +
      fermionAnnihilate b ∘ₗ fermionAnnihilate a = 0 := by
  have h := congrArg LinearMap.adjoint (fermionCreate_anticomm b a)
  simpa only [map_add, LinearMap.adjoint_comp, adjoint_fermionCreate, map_zero] using h

/-- Annihilation operators square to zero: `c_a c_a = 0`. -/
@[simp]
theorem fermionAnnihilate_comp_self (a : ι) :
    fermionAnnihilate a ∘ₗ fermionAnnihilate a = 0 := by
  have h := congrArg LinearMap.adjoint (fermionCreate_comp_self a)
  simpa only [LinearMap.adjoint_comp, adjoint_fermionCreate, map_zero] using h

/-- Canonical anticommutation relation between creation and annihilation operators:
`c†_a c_b + c_b c†_a = δ_{ab} I`. -/
theorem fermionCreate_annihilate_anticomm (a b : ι) :
    fermionCreate a ∘ₗ fermionAnnihilate b + fermionAnnihilate b ∘ₗ fermionCreate a =
      if a = b then LinearMap.id else 0 := by
  apply fockBasis_ext
  intro S
  simp only [LinearMap.add_apply, LinearMap.comp_apply]
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hne : a ≠ b := ne_of_lt hab
    simp only [hne, ↓reduceIte, LinearMap.zero_apply, fermionCreate_fockBasis,
      fermionAnnihilate_fockBasis]
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · simp [ha, hb, hne]
    · simp [ha, hb]
    · simp only [ha, hb, ↓reduceIte, map_smul, fermionCreate_fockBasis,
        fermionAnnihilate_fockBasis, Finset.mem_erase, Finset.mem_insert,
        and_false, or_true, smul_smul]
      have hset : insert a (S.erase b) = (insert a S).erase b := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_erase]
        by_cases hxb : x = b
        · subst hxb; simp [hne.symm]
        · simp [hxb]
      rw [hset, fermionSign_erase_of_ge S hab.le, fermionSign_insert_of_lt ha hab, ← add_smul]
      convert zero_smul ℂ (fockBasis ((insert a S).erase b)) using 2
      ring
    · simp [ha, hb, hne.symm]
  · simp only [↓reduceIte, LinearMap.id_apply, fermionCreate_fockBasis,
      fermionAnnihilate_fockBasis]
    by_cases ha : a ∈ S
    · simp [ha, smul_smul, fermionSign_erase_self, Finset.insert_erase ha]
    · simp [ha, smul_smul, fermionSign_insert_of_ge S le_rfl, Finset.erase_insert ha]
  · have hne : a ≠ b := ne_of_gt hba
    simp only [hne, ↓reduceIte, LinearMap.zero_apply, fermionCreate_fockBasis,
      fermionAnnihilate_fockBasis]
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · simp [ha, hb, hne]
    · simp [ha, hb]
    · simp only [ha, hb, ↓reduceIte, map_smul, fermionCreate_fockBasis,
        fermionAnnihilate_fockBasis, Finset.mem_erase, Finset.mem_insert,
        and_false, or_true, smul_smul]
      have hset : insert a (S.erase b) = (insert a S).erase b := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_erase]
        by_cases hxb : x = b
        · subst hxb; simp [hne.symm]
        · simp [hxb]
      rw [hset, fermionSign_erase_of_lt hb hba, fermionSign_insert_of_ge S hba.le, ← add_smul]
      convert zero_smul ℂ (fockBasis ((insert a S).erase b)) using 2
      ring
    · simp [ha, hb, hne.symm]

/-- The fermionic number operator `N = ∑_a c†_a c_a`. -/
noncomputable def fermionNumber : FermionicFock ι →ₗ[ℂ] FermionicFock ι :=
  ∑ a : ι, fermionCreate a ∘ₗ fermionAnnihilate a

lemma fermionNumber_def :
    (fermionNumber : FermionicFock ι →ₗ[ℂ] FermionicFock ι) =
      ∑ a : ι, fermionCreate a ∘ₗ fermionAnnihilate a := by rfl

/-- The occupation-number basis vector `|S⟩` is an eigenvector of `fermionNumber` with eigenvalue
`|S|`. -/
@[simp]
theorem fermionNumber_fockBasis (S : Finset ι) :
    fermionNumber (fockBasis S) = (S.card : ℂ) • fockBasis S := by
  rw [fermionNumber_def, LinearMap.sum_apply]
  have hterm : ∀ a : ι, (fermionCreate a ∘ₗ fermionAnnihilate a) (fockBasis S) =
      if a ∈ S then fockBasis S else 0 := by
    intro a
    simp only [LinearMap.comp_apply, fermionAnnihilate_fockBasis]
    by_cases ha : a ∈ S
    · simp [ha, smul_smul, fermionSign_erase_self, Finset.insert_erase ha]
    · simp [ha]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    Nat.cast_smul_eq_nsmul]

/-- The fermionic number operator is self-adjoint (`LinearMap.IsSymmetric`). -/
theorem fermionNumber_isSymmetric :
    (fermionNumber : FermionicFock ι →ₗ[ℂ] FermionicFock ι).IsSymmetric := by
  rw [LinearMap.isSymmetric_iff_isSelfAdjoint]
  have hadj : LinearMap.adjoint (fermionNumber (ι := ι)) = fermionNumber := by
    rw [fermionNumber_def, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [LinearMap.adjoint_comp, adjoint_fermionCreate, adjoint_fermionAnnihilate]
  exact hadj

end BasisAndCAR

section SlaterAndWick

variable {ι : Type u} [Fintype ι] [LinearOrder ι]

/-- Creation operator for a single-particle orbital `v ∈ EuclideanSpace ℂ ι`:
`b†_v = ∑_a v_a c†_a`. -/
noncomputable def orbitalCreate (v : EuclideanSpace ℂ ι) :
    FermionicFock ι →ₗ[ℂ] FermionicFock ι :=
  ∑ a : ι, v a • fermionCreate a

lemma orbitalCreate_def (v : EuclideanSpace ℂ ι) :
    orbitalCreate v = ∑ a : ι, v a • fermionCreate a := by rfl

/-- Annihilation operator for a single-particle orbital `v ∈ EuclideanSpace ℂ ι`:
`b_v = ∑_a conj(v_a) c_a`. -/
noncomputable def orbitalAnnihilate (v : EuclideanSpace ℂ ι) :
    FermionicFock ι →ₗ[ℂ] FermionicFock ι :=
  ∑ a : ι, star (v a) • fermionAnnihilate a

lemma orbitalAnnihilate_def (v : EuclideanSpace ℂ ι) :
    orbitalAnnihilate v = ∑ a : ι, star (v a) • fermionAnnihilate a := by rfl

@[simp]
lemma orbitalCreate_single (a : ι) :
    orbitalCreate (EuclideanSpace.single a (1 : ℂ)) = fermionCreate a := by
  simp [orbitalCreate_def, PiLp.single_apply]

@[simp]
lemma orbitalAnnihilate_single (a : ι) :
    orbitalAnnihilate (EuclideanSpace.single a (1 : ℂ)) = fermionAnnihilate a := by
  simp [orbitalAnnihilate_def, PiLp.single_apply]

@[simp]
lemma orbitalAnnihilate_fockVacuum (v : EuclideanSpace ℂ ι) :
    orbitalAnnihilate v fockVacuum = 0 := by
  simp [orbitalAnnihilate_def, LinearMap.sum_apply]

@[simp]
theorem adjoint_orbitalCreate (v : EuclideanSpace ℂ ι) :
    LinearMap.adjoint (orbitalCreate v) = orbitalAnnihilate v := by
  rw [orbitalCreate_def, orbitalAnnihilate_def, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smulₛₗ, adjoint_fermionCreate]
  rfl

@[simp]
theorem adjoint_orbitalAnnihilate (v : EuclideanSpace ℂ ι) :
    LinearMap.adjoint (orbitalAnnihilate v) = orbitalCreate v := by
  rw [← adjoint_orbitalCreate v, LinearMap.adjoint_adjoint]

theorem orbitalCreate_anticomm (u v : EuclideanSpace ℂ ι) :
    orbitalCreate u ∘ₗ orbitalCreate v + orbitalCreate v ∘ₗ orbitalCreate u = 0 := by
  change (orbitalCreate u) * (orbitalCreate v) + (orbitalCreate v) * (orbitalCreate u) = 0
  rw [orbitalCreate_def, orbitalCreate_def, Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun b a ↦ (v b * u a) • (fermionCreate b * fermionCreate a))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  rw [mul_comm (v b) (u a), ← smul_add]
  have h := fermionCreate_anticomm a b
  exact smul_eq_zero.mpr (Or.inr h)

theorem orbitalAnnihilate_anticomm (u v : EuclideanSpace ℂ ι) :
    orbitalAnnihilate u ∘ₗ orbitalAnnihilate v +
      orbitalAnnihilate v ∘ₗ orbitalAnnihilate u = 0 := by
  have h := congrArg LinearMap.adjoint (orbitalCreate_anticomm v u)
  simpa only [map_add, LinearMap.adjoint_comp, adjoint_orbitalCreate, map_zero] using h

/-- Canonical anticommutation relation for orbital operators:
`b_u b†_v + b†_v b_u = ⟪u, v⟫ I`. -/
theorem orbitalAnnihilate_create_anticomm (u v : EuclideanSpace ℂ ι) :
    orbitalAnnihilate u ∘ₗ orbitalCreate v + orbitalCreate v ∘ₗ orbitalAnnihilate u =
      ⟪u, v⟫_ℂ • LinearMap.id := by
  change (orbitalAnnihilate u) * (orbitalCreate v) +
      (orbitalCreate v) * (orbitalAnnihilate u) =
      ⟪u, v⟫_ℂ • (1 : Module.End ℂ (FermionicFock ι))
  rw [orbitalAnnihilate_def, orbitalCreate_def, Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun b a ↦ (v b * star (u a)) • (fermionCreate b * fermionAnnihilate a))]
  rw [← Finset.sum_add_distrib]
  have hsum : ∀ a : ι,
      (∑ b : ι, (star (u a) * v b) • (fermionAnnihilate a * fermionCreate b)) +
      (∑ b : ι, (v b * star (u a)) • (fermionCreate b * fermionAnnihilate a)) =
      (star (u a) * v a) • (1 : Module.End ℂ (FermionicFock ι)) := by
    intro a
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ b : ι,
        (star (u a) * v b) • (fermionAnnihilate a * fermionCreate b) +
        (v b * star (u a)) • (fermionCreate b * fermionAnnihilate a) =
        if b = a then (star (u a) * v a) • (1 : Module.End ℂ (FermionicFock ι)) else 0 := by
      intro b
      rw [mul_comm (v b) (star (u a)), ← smul_add, add_comm]
      have hcar : fermionCreate b * fermionAnnihilate a + fermionAnnihilate a * fermionCreate b =
          if b = a then 1 else 0 := fermionCreate_annihilate_anticomm b a
      rw [hcar]
      split_ifs with hba
      · subst hba; rfl
      · simp
    rw [Finset.sum_congr rfl fun b _ ↦ hterm b]
    simp
  simp_rw [hsum, ← Finset.sum_smul]
  congr 1
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [RCLike.inner_apply, mul_comm]

lemma orbitalAnnihilate_orbitalCreate_apply (u v : EuclideanSpace ℂ ι) (ψ : FermionicFock ι) :
    orbitalAnnihilate u (orbitalCreate v ψ) =
      ⟪u, v⟫_ℂ • ψ - orbitalCreate v (orbitalAnnihilate u ψ) := by
  have h := LinearMap.congr_fun (orbitalAnnihilate_create_anticomm u v) ψ
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply] at h
  exact eq_sub_of_add_eq h

lemma orbitalAnnihilate_orbitalAnnihilate_apply (u v : EuclideanSpace ℂ ι)
    (ψ : FermionicFock ι) :
    orbitalAnnihilate u (orbitalAnnihilate v ψ) =
      -orbitalAnnihilate v (orbitalAnnihilate u ψ) := by
  have h := LinearMap.congr_fun (orbitalAnnihilate_anticomm u v) ψ
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The Slater determinant `b†_{v_0} ⋯ b†_{v_{r-1}} |∅⟩` built from an ordered family of
single-particle orbitals `v : Fin r → EuclideanSpace ℂ ι`. -/
noncomputable def slaterDet :
    ∀ {r : ℕ}, (Fin r → EuclideanSpace ℂ ι) → FermionicFock ι
  | 0, _ => fockVacuum
  | _ + 1, v => orbitalCreate (v 0) (slaterDet (fun i ↦ v i.succ))

@[simp]
lemma slaterDet_zero (v : Fin 0 → EuclideanSpace ℂ ι) :
    slaterDet v = fockVacuum := by rfl

lemma slaterDet_succ {r : ℕ} (v : Fin (r + 1) → EuclideanSpace ℂ ι) :
    slaterDet v = orbitalCreate (v 0) (slaterDet (fun i ↦ v i.succ)) := by rfl

/-- An orbital annihilation operator orthogonal to every occupied orbital annihilates the Slater
determinant. -/
theorem orbitalAnnihilate_slaterDet_of_ortho {r : ℕ} {v : Fin r → EuclideanSpace ℂ ι}
    {w : EuclideanSpace ℂ ι} (hw : ∀ i, ⟪w, v i⟫_ℂ = 0) :
    orbitalAnnihilate w (slaterDet v) = 0 := by
  induction r with
  | zero => exact orbitalAnnihilate_fockVacuum w
  | succ r ih =>
    rw [slaterDet_succ, orbitalAnnihilate_orbitalCreate_apply, hw 0, zero_smul, zero_sub,
      ih (fun i ↦ hw i.succ), map_zero, neg_zero]

/-- A Slater determinant formed from an orthonormal family of orbitals has unit norm. -/
theorem inner_slaterDet_self {r : ℕ} {v : Fin r → EuclideanSpace ℂ ι}
    (hv : Orthonormal ℂ v) :
    ⟪slaterDet v, slaterDet v⟫_ℂ = 1 := by
  induction r with
  | zero =>
    rw [slaterDet_zero, fockVacuum_def, inner_fockBasis]
    simp
  | succ r ih =>
    have hv' : Orthonormal ℂ (fun i : Fin r ↦ v i.succ) :=
      hv.comp Fin.succ (Fin.succ_injective r)
    rw [slaterDet_succ, ← LinearMap.adjoint_inner_right, adjoint_orbitalCreate,
      orbitalAnnihilate_orbitalCreate_apply]
    have h0 : ⟪v 0, v 0⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hv.1 0]
      simp
    have horth : orbitalAnnihilate (v 0) (slaterDet (fun i : Fin r ↦ v i.succ)) = 0 :=
      orbitalAnnihilate_slaterDet_of_ortho fun i ↦ hv.2 (Fin.succ_ne_zero i).symm
    rw [h0, one_smul, horth, map_zero, sub_zero]
    exact ih hv'

theorem norm_slaterDet {r : ℕ} {v : Fin r → EuclideanSpace ℂ ι} (hv : Orthonormal ℂ v) :
    ‖slaterDet v‖ = 1 := by
  have h := inner_slaterDet_self hv
  rw [inner_self_eq_norm_sq_to_K] at h
  have hsq : ‖slaterDet v‖ ^ 2 = 1 := by
    have hcast : ((‖slaterDet v‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by simpa using h
    exact Complex.ofReal_injective hcast
  nlinarith [norm_nonneg (slaterDet v)]

/-- The one-body reduced density matrix (1-RDM) of a Fock state `ψ`:
`(oneRDM ψ) b a = ⟪ψ, c†_a c_b ψ⟫`. -/
noncomputable def oneRDM (ψ : FermionicFock ι) : Matrix ι ι ℂ :=
  Matrix.of fun b a ↦ ⟪ψ, (fermionCreate a ∘ₗ fermionAnnihilate b) ψ⟫_ℂ

lemma oneRDM_def (ψ : FermionicFock ι) :
    oneRDM ψ =
      Matrix.of fun b a ↦ ⟪ψ, (fermionCreate a ∘ₗ fermionAnnihilate b) ψ⟫_ℂ := by rfl

@[simp]
lemma oneRDM_apply (ψ : FermionicFock ι) (b a : ι) :
    oneRDM ψ b a = ⟪ψ, (fermionCreate a ∘ₗ fermionAnnihilate b) ψ⟫_ℂ := by rfl

/-- The 1-RDM of any Fock state is Hermitian. -/
theorem oneRDM_isHermitian (ψ : FermionicFock ι) : (oneRDM ψ).IsHermitian := by
  ext b a
  simp only [Matrix.conjTranspose_apply, oneRDM_apply, RCLike.star_def, LinearMap.comp_apply]
  rw [inner_conj_symm, ← LinearMap.adjoint_inner_right (fermionCreate b), adjoint_fermionCreate,
    ← adjoint_fermionCreate a, LinearMap.adjoint_inner_left]

/-- Orbital one-body expectation value on a Slater determinant:
`⟪Ψ, b†_u b_w Ψ⟫ = ∑_i ⟪w, v_i⟫ ⟪v_i, u⟫`. -/
theorem orbital_oneBody_expectation_slaterDet {r : ℕ} {v : Fin r → EuclideanSpace ℂ ι}
    (hv : Orthonormal ℂ v) (u w : EuclideanSpace ℂ ι) :
    ⟪slaterDet v, (orbitalCreate u ∘ₗ orbitalAnnihilate w) (slaterDet v)⟫_ℂ =
      ∑ i : Fin r, ⟪w, v i⟫_ℂ * ⟪v i, u⟫_ℂ := by
  induction r with
  | zero =>
    simp [slaterDet_zero]
  | succ r ih =>
    set ψ := slaterDet (fun i : Fin r ↦ v i.succ)
    have hv' : Orthonormal ℂ (fun i : Fin r ↦ v i.succ) :=
      hv.comp Fin.succ (Fin.succ_injective r)
    have hkill : orbitalAnnihilate (v 0) ψ = 0 :=
      orbitalAnnihilate_slaterDet_of_ortho fun i ↦ hv.2 (Fin.succ_ne_zero i).symm
    have hkill_w : orbitalAnnihilate (v 0) (orbitalAnnihilate w ψ) = 0 := by
      rw [orbitalAnnihilate_orbitalAnnihilate_apply, hkill, map_zero, neg_zero]
    have hv0 : ⟪v 0, v 0⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hv.1 0]; simp
    have hstep : orbitalAnnihilate (v 0)
        (orbitalCreate u (orbitalAnnihilate w (orbitalCreate (v 0) ψ))) =
        (⟪v 0, u⟫_ℂ * ⟪w, v 0⟫_ℂ) • ψ -
          ⟪v 0, u⟫_ℂ • orbitalCreate (v 0) (orbitalAnnihilate w ψ) +
        orbitalCreate u (orbitalAnnihilate w ψ) := by
      rw [orbitalAnnihilate_orbitalCreate_apply w (v 0) ψ, map_sub, map_smul,
        map_sub, map_smul, orbitalAnnihilate_orbitalCreate_apply (v 0) u,
        orbitalAnnihilate_orbitalCreate_apply (v 0) u, hkill, map_zero, sub_zero,
        orbitalAnnihilate_orbitalCreate_apply (v 0) (v 0), hv0, one_smul,
        hkill_w, map_zero, sub_zero]
      simp only [smul_smul, sub_sub_eq_add_sub, mul_comm ⟪w, v 0⟫_ℂ ⟪v 0, u⟫_ℂ]
      abel
    rw [slaterDet_succ, LinearMap.comp_apply, ← LinearMap.adjoint_inner_right,
      adjoint_orbitalCreate, hstep, inner_add_right, inner_sub_right,
      inner_smul_right, inner_smul_right]
    have hzero : ⟪ψ, orbitalCreate (v 0) (orbitalAnnihilate w ψ)⟫_ℂ = 0 := by
      rw [← LinearMap.adjoint_inner_left, adjoint_orbitalCreate, hkill, inner_zero_left]
    rw [hzero, mul_zero, sub_zero, inner_slaterDet_self hv', mul_one]
    have hih : ⟪ψ, orbitalCreate u (orbitalAnnihilate w ψ)⟫_ℂ =
        ∑ i : Fin r, ⟪w, v i.succ⟫_ℂ * ⟪v i.succ, u⟫_ℂ := ih hv'
    rw [hih, Fin.sum_univ_succ, mul_comm ⟪v 0, u⟫_ℂ ⟪w, v 0⟫_ℂ]

/-- Explicit formula for the 1-RDM of an orthonormal Slater determinant:
`(oneRDM (slaterDet v)) b a = ∑_i v_i(b) conj(v_i(a))`. -/
theorem oneRDM_slaterDet {r : ℕ} {v : Fin r → EuclideanSpace ℂ ι} (hv : Orthonormal ℂ v)
    (b a : ι) :
    oneRDM (slaterDet v) b a = ∑ i : Fin r, v i b * star (v i a) := by
  rw [oneRDM_apply, ← orbitalCreate_single a, ← orbitalAnnihilate_single b,
    orbital_oneBody_expectation_slaterDet hv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
  simp

/-- The 1-RDM of an orthonormal Slater determinant is idempotent: `P * P = P`. -/
theorem oneRDM_slaterDet_mul_self {r : ℕ} {v : Fin r → EuclideanSpace ℂ ι}
    (hv : Orthonormal ℂ v) :
    oneRDM (slaterDet v) * oneRDM (slaterDet v) = oneRDM (slaterDet v) := by
  ext b a
  simp only [Matrix.mul_apply, oneRDM_slaterDet hv]
  trans ∑ x : ι, ∑ i : Fin r, ∑ j : Fin r, v i b * star (v i x) * (v j x * star (v j a))
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner : ∑ x : ι, ∑ j : Fin r, v i b * star (v i x) * (v j x * star (v j a)) =
        ∑ j : Fin r, v i b * star (v j a) * ⟪v i, v j⟫_ℂ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [RCLike.inner_apply, Complex.star_def]
      ring
    rw [hinner]
    have hkron : ∀ j : Fin r, v i b * star (v j a) * ⟪v i, v j⟫_ℂ =
        if j = i then v i b * star (v i a) else 0 := by
      intro j
      by_cases hji : j = i
      · subst hji
        have h1 : ⟪v j, v j⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv.1 j]; simp
        rw [h1, mul_one]; simp
      · simp [hji, hv.2 (Ne.symm hji)]
    rw [Finset.sum_congr rfl fun j _ ↦ hkron j]
    simp

/-- The trace of the 1-RDM of an orthonormal `r`-particle Slater determinant equals `r`. -/
theorem trace_oneRDM_slaterDet {r : ℕ} {v : Fin r → EuclideanSpace ℂ ι}
    (hv : Orthonormal ℂ v) :
    (oneRDM (slaterDet v)).trace = (r : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, oneRDM_slaterDet hv]
  rw [Finset.sum_comm]
  have h1 : ∀ i : Fin r, ∑ a : ι, v i a * star (v i a) = 1 := by
    intro i
    have hnorm : ⟪v i, v i⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv.1 i]; simp
    rw [PiLp.inner_apply] at hnorm
    rw [← hnorm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [RCLike.inner_apply, Complex.star_def]
  simp_rw [h1]
  simp

/-- Orbital two-body Wick's theorem for Slater determinants:
`⟪Ψ, b†_{u₁} b†_{u₂} b_{w₁} b_{w₂} Ψ⟫` equals
`P(w₂, u₁) P(w₁, u₂) - P(w₁, u₁) P(w₂, u₂)`. -/
theorem orbital_wick_slaterDet {r : ℕ} {v : Fin r → EuclideanSpace ℂ ι}
    (hv : Orthonormal ℂ v) (u₁ u₂ w₁ w₂ : EuclideanSpace ℂ ι) :
    ⟪slaterDet v,
        (orbitalCreate u₁ ∘ₗ orbitalCreate u₂ ∘ₗ
          orbitalAnnihilate w₁ ∘ₗ orbitalAnnihilate w₂) (slaterDet v)⟫_ℂ =
      (∑ i : Fin r, ⟪w₂, v i⟫_ℂ * ⟪v i, u₁⟫_ℂ) *
          (∑ i : Fin r, ⟪w₁, v i⟫_ℂ * ⟪v i, u₂⟫_ℂ) -
        (∑ i : Fin r, ⟪w₁, v i⟫_ℂ * ⟪v i, u₁⟫_ℂ) *
          (∑ i : Fin r, ⟪w₂, v i⟫_ℂ * ⟪v i, u₂⟫_ℂ) := by
  induction r with
  | zero =>
    simp [slaterDet_zero]
  | succ r ih =>
    set ψ := slaterDet (fun i : Fin r ↦ v i.succ)
    have hv' : Orthonormal ℂ (fun i : Fin r ↦ v i.succ) :=
      hv.comp Fin.succ (Fin.succ_injective r)
    have hkill : orbitalAnnihilate (v 0) ψ = 0 :=
      orbitalAnnihilate_slaterDet_of_ortho fun i ↦ hv.2 (Fin.succ_ne_zero i).symm
    have hkill_w : ∀ w : EuclideanSpace ℂ ι,
        orbitalAnnihilate (v 0) (orbitalAnnihilate w ψ) = 0 := by
      intro w; rw [orbitalAnnihilate_orbitalAnnihilate_apply, hkill, map_zero, neg_zero]
    have hkill_ww :
        orbitalAnnihilate (v 0) (orbitalAnnihilate w₁ (orbitalAnnihilate w₂ ψ)) = 0 := by
      rw [orbitalAnnihilate_orbitalAnnihilate_apply, hkill_w w₂, map_zero, neg_zero]
    have hv0 : ⟪v 0, v 0⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hv.1 0]; simp
    have hright : orbitalAnnihilate w₁ (orbitalAnnihilate w₂ (orbitalCreate (v 0) ψ)) =
        ⟪w₂, v 0⟫_ℂ • orbitalAnnihilate w₁ ψ -
          ⟪w₁, v 0⟫_ℂ • orbitalAnnihilate w₂ ψ +
          orbitalCreate (v 0) (orbitalAnnihilate w₁ (orbitalAnnihilate w₂ ψ)) := by
      rw [orbitalAnnihilate_orbitalCreate_apply w₂ (v 0) ψ, map_sub, map_smul,
        orbitalAnnihilate_orbitalCreate_apply w₁ (v 0), sub_sub_eq_add_sub, add_comm]
      abel
    have hleft : ∀ φ : FermionicFock ι,
        orbitalAnnihilate (v 0) (orbitalCreate u₁ (orbitalCreate u₂ φ)) =
        ⟪v 0, u₁⟫_ℂ • orbitalCreate u₂ φ -
          ⟪v 0, u₂⟫_ℂ • orbitalCreate u₁ φ +
          orbitalCreate u₁ (orbitalCreate u₂ (orbitalAnnihilate (v 0) φ)) := by
      intro φ
      rw [orbitalAnnihilate_orbitalCreate_apply (v 0) u₁,
        orbitalAnnihilate_orbitalCreate_apply (v 0) u₂, map_sub, map_smul,
        sub_sub_eq_add_sub, add_comm]
      abel
    have hzero_v0 : ∀ φ : FermionicFock ι, ⟪ψ, orbitalCreate (v 0) φ⟫_ℂ = 0 := by
      intro φ
      rw [← LinearMap.adjoint_inner_left, adjoint_orbitalCreate, hkill, inner_zero_left]
    have horb_c : ∀ (u : EuclideanSpace ℂ ι) (φ : FermionicFock ι),
        ⟪ψ, orbitalCreate u (orbitalCreate (v 0) φ)⟫_ℂ = 0 := by
      intro u φ
      have hcomm := LinearMap.congr_fun (orbitalCreate_anticomm u (v 0)) φ
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at hcomm
      have heq : orbitalCreate u (orbitalCreate (v 0) φ) =
          -orbitalCreate (v 0) (orbitalCreate u φ) := eq_neg_of_add_eq_zero_left hcomm
      rw [heq, inner_neg_right, hzero_v0, neg_zero]
    have hann_rhs : orbitalAnnihilate (v 0)
        (⟪w₂, v 0⟫_ℂ • orbitalAnnihilate w₁ ψ -
          ⟪w₁, v 0⟫_ℂ • orbitalAnnihilate w₂ ψ +
          orbitalCreate (v 0) (orbitalAnnihilate w₁ (orbitalAnnihilate w₂ ψ))) =
        orbitalAnnihilate w₁ (orbitalAnnihilate w₂ ψ) := by
      rw [map_add, map_sub, map_smul, map_smul, hkill_w w₁, hkill_w w₂,
        smul_zero, smul_zero, sub_self, zero_add,
        orbitalAnnihilate_orbitalCreate_apply (v 0) (v 0), hv0, one_smul,
        hkill_ww, map_zero, sub_zero]
    rw [slaterDet_succ, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      ← LinearMap.adjoint_inner_right, adjoint_orbitalCreate]
    change ⟪ψ, orbitalAnnihilate (v 0)
        (orbitalCreate u₁ (orbitalCreate u₂
          (orbitalAnnihilate w₁ (orbitalAnnihilate w₂ (orbitalCreate (v 0) ψ)))))⟫_ℂ = _
    rw [hright, hleft, hann_rhs]
    simp only [map_add, map_sub, map_smul, inner_add_right, inner_sub_right, inner_smul_right,
      horb_c, add_zero]
    have h1 : ⟪ψ, orbitalCreate u₂ (orbitalAnnihilate w₁ ψ)⟫_ℂ =
        ∑ i : Fin r, ⟪w₁, v i.succ⟫_ℂ * ⟪v i.succ, u₂⟫_ℂ :=
      orbital_oneBody_expectation_slaterDet hv' u₂ w₁
    have h2 : ⟪ψ, orbitalCreate u₂ (orbitalAnnihilate w₂ ψ)⟫_ℂ =
        ∑ i : Fin r, ⟪w₂, v i.succ⟫_ℂ * ⟪v i.succ, u₂⟫_ℂ :=
      orbital_oneBody_expectation_slaterDet hv' u₂ w₂
    have h3 : ⟪ψ, orbitalCreate u₁ (orbitalAnnihilate w₁ ψ)⟫_ℂ =
        ∑ i : Fin r, ⟪w₁, v i.succ⟫_ℂ * ⟪v i.succ, u₁⟫_ℂ :=
      orbital_oneBody_expectation_slaterDet hv' u₁ w₁
    have h4 : ⟪ψ, orbitalCreate u₁ (orbitalAnnihilate w₂ ψ)⟫_ℂ =
        ∑ i : Fin r, ⟪w₂, v i.succ⟫_ℂ * ⟪v i.succ, u₁⟫_ℂ :=
      orbital_oneBody_expectation_slaterDet hv' u₁ w₂
    have h5 : ⟪ψ, orbitalCreate u₁ (orbitalCreate u₂
        (orbitalAnnihilate w₁ (orbitalAnnihilate w₂ ψ)))⟫_ℂ =
        (∑ i : Fin r, ⟪w₂, v i.succ⟫_ℂ * ⟪v i.succ, u₁⟫_ℂ) *
          (∑ i : Fin r, ⟪w₁, v i.succ⟫_ℂ * ⟪v i.succ, u₂⟫_ℂ) -
        (∑ i : Fin r, ⟪w₁, v i.succ⟫_ℂ * ⟪v i.succ, u₁⟫_ℂ) *
          (∑ i : Fin r, ⟪w₂, v i.succ⟫_ℂ * ⟪v i.succ, u₂⟫_ℂ) :=
      ih hv'
    rw [h1, h2, h3, h4, h5]
    simp only [Fin.sum_univ_succ]
    ring

/-- Two-body Wick's theorem in the single-particle basis:
`⟪Ψ, c†_a c†_b c_c c_d Ψ⟫ = P_{da} P_{cb} - P_{ca} P_{db}` where `P = oneRDM Ψ`. -/
theorem wick_slaterDet {r : ℕ} {v : Fin r → EuclideanSpace ℂ ι} (hv : Orthonormal ℂ v)
    (a b c d : ι) :
    ⟪slaterDet v,
        (fermionCreate a ∘ₗ fermionCreate b ∘ₗ
          fermionAnnihilate c ∘ₗ fermionAnnihilate d) (slaterDet v)⟫_ℂ =
      oneRDM (slaterDet v) d a * oneRDM (slaterDet v) c b -
      oneRDM (slaterDet v) c a * oneRDM (slaterDet v) d b := by
  rw [← orbitalCreate_single a, ← orbitalCreate_single b,
    ← orbitalAnnihilate_single c, ← orbitalAnnihilate_single d,
    orbital_wick_slaterDet hv]
  have hpair : ∀ x y : ι,
      ∑ i : Fin r, ⟪EuclideanSpace.single x (1 : ℂ), v i⟫_ℂ *
        ⟪v i, EuclideanSpace.single y (1 : ℂ)⟫_ℂ = oneRDM (slaterDet v) x y := by
    intro x y
    rw [oneRDM_slaterDet hv]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
    simp
  rw [hpair d a, hpair c b, hpair c a, hpair d b]

/-- Shifted one-body fermion operator associated with a matrix `A : Matrix ι ι ℂ`:
`ρ_A = ∑_{a, b} A_{ab} c†_a c_b - (1/2) Tr(A) I`. -/
noncomputable def shiftedOneBodyOp (A : Matrix ι ι ℂ) :
    FermionicFock ι →ₗ[ℂ] FermionicFock ι :=
  (∑ a : ι, ∑ b : ι, A a b • (fermionCreate a ∘ₗ fermionAnnihilate b)) -
    ((1 / 2 : ℂ) * A.trace) • LinearMap.id

lemma shiftedOneBodyOp_def (A : Matrix ι ι ℂ) :
    shiftedOneBodyOp A =
      (∑ a : ι, ∑ b : ι, A a b • (fermionCreate a ∘ₗ fermionAnnihilate b)) -
        ((1 / 2 : ℂ) * A.trace) • LinearMap.id := by rfl

/-- Adjoint of a shifted one-body operator: `(ρ_A)† = ρ_{Aᴴ}`. -/
@[simp]
theorem adjoint_shiftedOneBodyOp (A : Matrix ι ι ℂ) :
    LinearMap.adjoint (shiftedOneBodyOp A) = shiftedOneBodyOp Aᴴ := by
  rw [shiftedOneBodyOp_def, shiftedOneBodyOp_def, map_sub, map_sum, map_smulₛₗ,
    LinearMap.adjoint_id]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smulₛₗ, LinearMap.adjoint_comp, adjoint_fermionCreate, adjoint_fermionAnnihilate]
    rfl
  · congr 1
    rw [Matrix.trace_conjTranspose, map_mul, map_div₀, map_one, map_ofNat]
    rfl

/-- Expectation value of `ρ_A` on a unit-norm state `ψ` equals `Tr(A (P - 1/2 I))`. -/
theorem expectation_shiftedOneBodyOp {ψ : FermionicFock ι} (hψ : ⟪ψ, ψ⟫_ℂ = 1)
    (A : Matrix ι ι ℂ) :
    ⟪ψ, shiftedOneBodyOp A ψ⟫_ℂ =
      (A * (oneRDM ψ - (1 / 2 : ℂ) • (1 : Matrix ι ι ℂ))).trace := by
  rw [shiftedOneBodyOp_def, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    inner_sub_right, inner_smul_right, hψ, mul_one, LinearMap.sum_apply, inner_sum]
  have hsum : ∑ a : ι,
      ⟪ψ, (∑ b : ι, A a b • (fermionCreate a ∘ₗ fermionAnnihilate b)) ψ⟫_ℂ =
        (A * oneRDM ψ).trace := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, oneRDM_apply]
  rw [hsum, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
    smul_eq_mul]

/-- Exact quadratic expectation value of `ρ_A ∘ ρ_B` on an orthonormal Slater determinant
`Ψ` with 1-RDM `P = oneRDM Ψ`:
`⟪Ψ, (ρ_A ∘ ρ_B) Ψ⟫ = Tr(A Q) Tr(B Q) + Tr(A (I - P) B P)`, where `Q = P - (1/2) I`. -/
theorem quadratic_expectation_slaterDet {r : ℕ} {v : Fin r → EuclideanSpace ℂ ι}
    (hv : Orthonormal ℂ v) (A B : Matrix ι ι ℂ) :
    let P := oneRDM (slaterDet v)
    let Q := P - (1 / 2 : ℂ) • (1 : Matrix ι ι ℂ)
    ⟪slaterDet v, (shiftedOneBodyOp A ∘ₗ shiftedOneBodyOp B) (slaterDet v)⟫_ℂ =
      (A * Q).trace * (B * Q).trace + (A * ((1 : Matrix ι ι ℂ) - P) * B * P).trace := by
  intro P Q
  set Ψ := slaterDet v
  have hΨ : ⟪Ψ, Ψ⟫_ℂ = 1 := inner_slaterDet_self hv
  set cA : ℂ := (1 / 2 : ℂ) * A.trace
  set cB : ℂ := (1 / 2 : ℂ) * B.trace
  set T_A : FermionicFock ι →ₗ[ℂ] FermionicFock ι :=
    ∑ a : ι, ∑ b : ι, A a b • (fermionCreate a ∘ₗ fermionAnnihilate b)
  set T_B : FermionicFock ι →ₗ[ℂ] FermionicFock ι :=
    ∑ a : ι, ∑ b : ι, B a b • (fermionCreate a ∘ₗ fermionAnnihilate b)
  have hTA : ⟪Ψ, T_A Ψ⟫_ℂ = (A * P).trace := by
    simp only [T_A, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, P, Ψ, oneRDM_apply]
  have hTB : ⟪Ψ, T_B Ψ⟫_ℂ = (B * P).trace := by
    simp only [T_B, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, P, Ψ, oneRDM_apply]
  have hnormal : ∀ a b c d : ι,
      fermionCreate a ∘ₗ fermionAnnihilate b ∘ₗ fermionCreate c ∘ₗ fermionAnnihilate d =
        (if c = b then fermionCreate a ∘ₗ fermionAnnihilate d else 0) +
        fermionCreate a ∘ₗ fermionCreate c ∘ₗ
          fermionAnnihilate d ∘ₗ fermionAnnihilate b := by
    intro a b c d
    have hbc : fermionAnnihilate b ∘ₗ fermionCreate c =
        (if c = b then LinearMap.id else 0) - fermionCreate c ∘ₗ fermionAnnihilate b :=
      eq_sub_of_add_eq' (fermionCreate_annihilate_anticomm c b)
    have hbd : fermionAnnihilate b ∘ₗ fermionAnnihilate d =
        -(fermionAnnihilate d ∘ₗ fermionAnnihilate b) :=
      eq_neg_of_add_eq_zero_left (fermionAnnihilate_anticomm b d)
    calc fermionCreate a ∘ₗ fermionAnnihilate b ∘ₗ
          fermionCreate c ∘ₗ fermionAnnihilate d
        = fermionCreate a ∘ₗ ((fermionAnnihilate b ∘ₗ fermionCreate c) ∘ₗ
            fermionAnnihilate d) := rfl
      _ = fermionCreate a ∘ₗ (((if c = b then LinearMap.id else 0) -
            fermionCreate c ∘ₗ fermionAnnihilate b) ∘ₗ fermionAnnihilate d) := by rw [hbc]
      _ = (if c = b then fermionCreate a ∘ₗ fermionAnnihilate d else 0) -
            fermionCreate a ∘ₗ fermionCreate c ∘ₗ (fermionAnnihilate b ∘ₗ
              fermionAnnihilate d) := by
          split_ifs <;> simp [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc]
      _ = (if c = b then fermionCreate a ∘ₗ fermionAnnihilate d else 0) +
            fermionCreate a ∘ₗ fermionCreate c ∘ₗ fermionAnnihilate d ∘ₗ
              fermionAnnihilate b := by
          rw [hbd, LinearMap.comp_neg, LinearMap.comp_neg, sub_neg_eq_add]
  have hTAB : ⟪Ψ, (T_A ∘ₗ T_B) Ψ⟫_ℂ =
      (A * P).trace * (B * P).trace + (A * B * P).trace - (A * P * B * P).trace := by
    have hexpand : ⟪Ψ, (T_A ∘ₗ T_B) Ψ⟫_ℂ =
        ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
          A a b * B c d * ((if c = b then P d a else 0) + (P b a * P d c - P d a * P b c)) := by
      have hmul : T_A ∘ₗ T_B = ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
          (A a b * B c d) • (fermionCreate a ∘ₗ fermionAnnihilate b ∘ₗ
            fermionCreate c ∘ₗ fermionAnnihilate d) := by
        change T_A * T_B = _
        rw [show T_A = ∑ a : ι, ∑ b : ι,
              A a b • (fermionCreate a ∘ₗ fermionAnnihilate b) from rfl,
          show T_B = ∑ c : ι, ∑ d : ι,
              B c d • (fermionCreate c ∘ₗ fermionAnnihilate d) from rfl]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [smul_mul_assoc, mul_smul_comm, smul_smul]
        rfl
      rw [hmul]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      congr 1
      rw [hnormal a b c d, LinearMap.add_apply, inner_add_right, wick_slaterDet hv a c d b]
      congr 1
      split_ifs <;> simp [P, Ψ, oneRDM_apply]
    rw [hexpand]
    have h1 : (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
        A a b * B c d * (if c = b then P d a else 0)) = (A * B * P).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      trans ∑ b : ι, ∑ d : ι, A a b * B b d * P d a
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        simp
      · rw [Finset.sum_comm]
    have h2 : (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
        A a b * B c d * (P b a * P d c)) = (A * P).trace * (B * P).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      ring
    have h3 : (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
        A a b * B c d * (P d a * P b c)) = (A * P * B * P).trace := by
      have hmul : (A * P * B * P).trace =
          ∑ a : ι, ∑ c : ι, (A * P) a c * (B * P) c a := by
        rw [Matrix.mul_assoc (A * P) B P]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [hmul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [Matrix.mul_apply]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      ring
    have hsplit : (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
        A a b * B c d * ((if c = b then P d a else 0) + (P b a * P d c - P d a * P b c))) =
        (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
          A a b * B c d * (if c = b then P d a else 0)) +
        ((∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, A a b * B c d * (P b a * P d c)) -
        (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, A a b * B c d * (P d a * P b c))) := by
      simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hsplit, h1, h2, h3]
    ring
  have hexp : ⟪Ψ, (shiftedOneBodyOp A ∘ₗ shiftedOneBodyOp B) Ψ⟫_ℂ =
      ⟪Ψ, (T_A ∘ₗ T_B) Ψ⟫_ℂ - cB * ⟪Ψ, T_A Ψ⟫_ℂ -
        cA * ⟪Ψ, T_B Ψ⟫_ℂ + cA * cB := by
    have hcomp : (shiftedOneBodyOp A ∘ₗ shiftedOneBodyOp B) Ψ =
        (T_A ∘ₗ T_B) Ψ - cB • T_A Ψ - cA • T_B Ψ + (cA * cB) • Ψ := by
      have hmul_comm : cB * cA = cA * cB := mul_comm cB cA
      simp only [shiftedOneBodyOp_def, T_A, T_B, cA, cB, LinearMap.comp_apply,
        LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul,
        smul_sub, smul_smul, hmul_comm]
      abel
    rw [hcomp, inner_add_right, inner_sub_right, inner_sub_right,
      inner_smul_right, inner_smul_right, inner_smul_right, hΨ, mul_one]
  rw [hexp, hTAB, hTA, hTB]
  have hAQ : (A * Q).trace = (A * P).trace - cA := by
    simp [Q, cA, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  have hBQ : (B * Q).trace = (B * P).trace - cB := by
    simp [Q, cB, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  have hmid : (A * ((1 : Matrix ι ι ℂ) - P) * B * P).trace =
      (A * B * P).trace - (A * P * B * P).trace := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_mul, Matrix.trace_sub]
  rw [hAQ, hBQ, hmid]
  ring

/-- Every Hermitian idempotent matrix `P` of trace `r` is realized as the 1-RDM of an orthonormal
`r`-particle Slater determinant. -/
theorem exists_slaterDet_oneRDM_eq {P : Matrix ι ι ℂ} (hH : P.IsHermitian)
    (hIdem : P * P = P) {r : ℕ} (htr : P.trace = (r : ℂ)) :
    ∃ v : Fin r → EuclideanSpace ℂ ι, Orthonormal ℂ v ∧ oneRDM (slaterDet v) = P := by
  have heig : ∀ i : ι, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := by
    intro i
    have hmul : P *ᵥ (hH.eigenvectorBasis i : ι → ℂ) =
        (hH.eigenvalues i : ℂ) • (hH.eigenvectorBasis i : ι → ℂ) :=
      hH.mulVec_eigenvectorBasis i
    have hsq : (P * P) *ᵥ (hH.eigenvectorBasis i : ι → ℂ) =
        ((hH.eigenvalues i : ℂ) * (hH.eigenvalues i : ℂ)) •
          (hH.eigenvectorBasis i : ι → ℂ) := by
      rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_smul, hmul, smul_smul]
    rw [hIdem, hmul] at hsq
    have hne : (hH.eigenvectorBasis i : ι → ℂ) ≠ 0 := by
      intro hzero
      have hnorm : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
      have hvec : hH.eigenvectorBasis i = 0 := by
        ext j
        exact congrFun hzero j
      rw [hvec, norm_zero] at hnorm
      norm_num at hnorm
    have hscalar : (hH.eigenvalues i : ℂ) =
        (hH.eigenvalues i : ℂ) * (hH.eigenvalues i : ℂ) :=
      smul_left_injective ℂ hne hsq
    have hreal : hH.eigenvalues i = hH.eigenvalues i * hH.eigenvalues i := by
      exact_mod_cast hscalar
    have hfac : hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  let S : Finset ι := Finset.univ.filter (fun i ↦ hH.eigenvalues i = 1)
  have htrS : P.trace = (S.card : ℂ) := by
    rw [hH.trace_eq_sum_eigenvalues]
    have hterm : ∀ i : ι, (hH.eigenvalues i : ℂ) = if i ∈ S then 1 else 0 := by
      intro i
      rcases heig i with h0 | h1
      · have hnot : i ∉ S := by simp [S, h0]
        simp [h0, hnot]
      · have hmem : i ∈ S := by simp [S, h1]
        simp [h1, hmem]
    refine (Finset.sum_congr rfl fun i _ ↦ hterm i).trans ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : Fintype.card S = r := by
    rw [Fintype.card_coe]
    have : (S.card : ℂ) = (r : ℂ) := htrS.symm.trans htr
    exact_mod_cast this
  let e : Fin r ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  let v : Fin r → EuclideanSpace ℂ ι := fun j ↦ hH.eigenvectorBasis (e j).val
  have hv : Orthonormal ℂ v := by
    have hinj : Function.Injective (fun j : Fin r ↦ (e j).val) :=
      Subtype.val_injective.comp e.injective
    exact hH.eigenvectorBasis.orthonormal.comp _ hinj
  refine ⟨v, hv, ?_⟩
  ext b a
  rw [oneRDM_slaterDet hv]
  have hsum_e : ∑ j : Fin r, v j b * star (v j a) =
      ∑ i ∈ S, (hH.eigenvectorBasis i : ι → ℂ) b *
        star ((hH.eigenvectorBasis i : ι → ℂ) a) := by
    calc ∑ j : Fin r, v j b * star (v j a)
        = ∑ s : S, (hH.eigenvectorBasis s.val : ι → ℂ) b *
            star ((hH.eigenvectorBasis s.val : ι → ℂ) a) :=
          Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
      _ = ∑ i ∈ S, (hH.eigenvectorBasis i : ι → ℂ) b *
            star ((hH.eigenvectorBasis i : ι → ℂ) a) :=
          Finset.sum_coe_sort S (fun i ↦
            (hH.eigenvectorBasis i : ι → ℂ) b * star ((hH.eigenvectorBasis i : ι → ℂ) a))
  rw [hsum_e]
  have hPba : P b a = ∑ i : ι, (hH.eigenvectorBasis i : ι → ℂ) b *
      (hH.eigenvalues i : ℂ) * star ((hH.eigenvectorBasis i : ι → ℂ) a) := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.star_apply, Matrix.IsHermitian.eigenvectorUnitary_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply]
    rfl
  rw [hPba, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ hH.eigenvalues i = 1)]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ hH.eigenvalues i = 1),
      (hH.eigenvectorBasis i : ι → ℂ) b * (hH.eigenvalues i : ℂ) *
        star ((hH.eigenvectorBasis i : ι → ℂ) a) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hne1 : hH.eigenvalues i ≠ 1 := (Finset.mem_filter.mp hi).2
    have h0 : hH.eigenvalues i = 0 := (heig i).resolve_right hne1
    simp [h0]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have h1 : hH.eigenvalues i = 1 := (Finset.mem_filter.mp hi).2
  simp [h1]

end SlaterAndWick

section Witnesses

/-- Concrete two-mode witness: the single-particle Slater determinant occupying mode `0` on `Fin 2`
has unit norm, 1-RDM `diag(1, 0)`, and satisfies the nontrivial anticommutation relation
`c†_0 c_0 + c_0 c†_0 = I`. -/
example :
    let v : Fin 1 → EuclideanSpace ℂ (Fin 2) := fun _ ↦ EuclideanSpace.single (0 : Fin 2) 1
    Orthonormal ℂ v ∧ ‖slaterDet v‖ = 1 ∧
      oneRDM (slaterDet v) = Matrix.diagonal ![1, 0] ∧
      fermionCreate (0 : Fin 2) ∘ₗ fermionAnnihilate 0 +
        fermionAnnihilate 0 ∘ₗ fermionCreate 0 = LinearMap.id := by
  intro v
  have hv : Orthonormal ℂ v := by
    refine ⟨fun i ↦ ?_, fun i j h ↦ absurd (Subsingleton.elim i j) h⟩
    simp [v, PiLp.norm_single]
  refine ⟨hv, norm_slaterDet hv, ?_, ?_⟩
  · ext i j
    rw [oneRDM_slaterDet hv]
    fin_cases i <;> fin_cases j <;> simp [v]
  · simpa using fermionCreate_annihilate_anticomm (0 : Fin 2) 0

/-- Sharpness witness on `Fin 2`: distinct creation operators do not commute
(`c†_0 c†_1 ≠ c†_1 c†_0`), reflecting fermionic antisymmetry. -/
theorem fermionCreate_finTwo_noncommute :
    fermionCreate (0 : Fin 2) ∘ₗ fermionCreate 1 ≠
      fermionCreate (1 : Fin 2) ∘ₗ fermionCreate 0 := by
  intro h
  have hval := LinearMap.congr_fun h fockVacuum
  simp only [LinearMap.comp_apply, fockVacuum_def, fermionCreate_fockBasis,
    Finset.notMem_empty, ↓reduceIte, fermionSign_empty, one_smul] at hval
  have h0_not : (0 : Fin 2) ∉ insert (1 : Fin 2) (∅ : Finset (Fin 2)) := by decide
  have h1_not : (1 : Fin 2) ∉ insert (0 : Fin 2) (∅ : Finset (Fin 2)) := by decide
  simp only [h0_not, h1_not, ↓reduceIte, Finset.insert_comm (0 : Fin 2) 1 ∅] at hval
  have h01 : fermionSign (insert (1 : Fin 2) (∅ : Finset (Fin 2))) 0 = 1 := by
    have hc : ({x ∈ insert (1 : Fin 2) (∅ : Finset (Fin 2)) | x < 0}).card = 0 := by decide
    rw [fermionSign_def, hc, pow_zero]
  have h10 : fermionSign (insert (0 : Fin 2) (∅ : Finset (Fin 2))) 1 = -1 := by
    have hc : ({x ∈ insert (0 : Fin 2) (∅ : Finset (Fin 2)) | x < 1}).card = 1 := by decide
    rw [fermionSign_def, hc, pow_one]
  rw [h01, h10, one_smul] at hval
  have hcoeff := congrArg
    (fun x : FermionicFock (Fin 2) ↦ x (insert 1 (insert 0 (∅ : Finset (Fin 2))))) hval
  simp [fockBasis_def] at hcoeff
  norm_num at hcoeff

end Witnesses

end QuantumInformation
