/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.LocalRing.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.Data.ZMod.LocalRing

/-!
# Diagonal Similarity over Local Rings, Similarity Classes, and `GL_n(ZMod (p ^ k))`

This module develops three foundational topics on matrix similarity and general linear groups over
commutative, local, and finite prime-power rings, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Diagonal similarity uniqueness over local commutative rings**:
   Over any commutative local ring `R`, two diagonal matrices `Matrix.diagonal d` and
   `Matrix.diagonal d'` are conjugate under `GL ι R` if and only if `d'` is obtained from `d` by a
   permutation `σ : Equiv.Perm ι` (`Matrix.isConj_diagonal_iff_exists_perm`), equivalently when
   their diagonal entry multisets coincide (`Matrix.diagMultiset_eq_of_isConj` and
   `Matrix.isConj_diagonal_iff_diagMultiset_eq`). Sharpness of the local-ring hypothesis is
   witnessed over `ZMod 6`, where `diag(2, 3)` and `diag(5, 0)` are conjugate despite having
   disjoint diagonal entry sets (`Matrix.not_isLocalRing_zmod_six`,
   `Matrix.isConj_diagonal_zmod_six_witness`).
2. **Matrix similarity classes and centralizer orbit-stabilizer**:
   The similarity class `Matrix.similarityClass A` as the conjugation orbit under
   `ConjAct (GL ι R)` and the centralizer subgroup `Matrix.centralizerGL A ≤ GL ι R`, together
   with the orbit-stabilizer product identity
   `Nat.card (Matrix.similarityClass A) * Nat.card (Matrix.centralizerGL A) = Nat.card (GL ι R)`,
   divisibility, and exact quotient formula `Matrix.natCard_similarityClass_eq_div` over finite
   commutative rings.
3. **Reduction modulo `p` and order of $\mathrm{GL}_n(\mathbb{Z}/p^k\mathbb{Z})$**:
   For a prime `p` and `k ≥ 1`, the entrywise reduction homomorphism
   `Matrix.GeneralLinearGroup.zmodCastHom : GL ι (ZMod (p ^ k)) →* GL ι (ZMod p)`, its
   surjectivity (`Matrix.GeneralLinearGroup.zmodCastHom_surjective`), explicit identification of
   its principal congruence kernel with `Matrix ι ι (ZMod (p ^ (k - 1)))`
   (`Matrix.GeneralLinearGroup.kerZModCastHomEquiv`), the closed-form group order
   `Matrix.GeneralLinearGroup.natCard_zmod_prime_pow` and its `Fin n` and `Icc` specializations,
   and concrete computations over `ZMod 4` and `ZMod 9` (including a `24`-element similarity class
   of `diag(0, 1)` in `M₂(ZMod 4)`).

## Main definitions

* `Matrix.similarityClass`: conjugation orbit of a matrix under `ConjAct (GL ι R)`.
* `Matrix.centralizerGL`: centralizer subgroup of a matrix inside `GL ι R`.
* `Matrix.GeneralLinearGroup.zmodCastHom`: entrywise reduction modulo `p` on
  `GL ι (ZMod (p ^ k))`.
* `Matrix.GeneralLinearGroup.kerZModCastHomEquiv`: explicit bijection between
  `(Matrix.GeneralLinearGroup.zmodCastHom ι p hk).ker` and `Matrix ι ι (ZMod (p ^ (k - 1)))`.

## Main results

* `Matrix.isConj_diagonal_comp_perm`, `Matrix.isConj_diagonal_iff_exists_perm`,
  `Matrix.exists_perm_of_isConj_diagonal_of_isConj`, `Matrix.diagMultiset_eq_of_isConj`,
  `Matrix.isConj_diagonal_of_diagMultiset_eq`, `Matrix.isConj_diagonal_iff_diagMultiset_eq`:
  permutation and multiset uniqueness for similarity of diagonal matrices over local commutative
  rings.
* `Matrix.not_isLocalRing_zmod_six`, `Matrix.isConj_diagonal_zmod_six_witness`:
  sharpness counterexample over `ZMod 6`.
* `Matrix.natCard_similarityClass_mul_natCard_centralizerGL`,
  `Matrix.natCard_centralizerGL_dvd_natCard_GL`, `Matrix.natCard_similarityClass_eq_div`:
  similarity-class and centralizer orbit-stabilizer counting over commutative rings.
* `Matrix.GeneralLinearGroup.zmodCastHom_surjective`,
  `Matrix.GeneralLinearGroup.isUnit_det_one_add_p_mul`,
  `Matrix.GeneralLinearGroup.mem_ker_mk_one_add_p_mul`,
  `Matrix.GeneralLinearGroup.natCard_ker_zmodCastHom`,
  `Matrix.GeneralLinearGroup.natCard_zmod_prime_pow`,
  `Matrix.GeneralLinearGroup.natCard_fin_zmod_prime_pow`,
  `Matrix.GeneralLinearGroup.natCard_fin_zmod_prime_pow_Icc`:
  surjectivity, congruence kernel cardinality, and closed-form order of `GL ι (ZMod (p ^ k))`.
* `Matrix.GeneralLinearGroup.natCard_GL_fin_two_zmod_four`,
  `Matrix.GeneralLinearGroup.natCard_GL_fin_two_zmod_nine`,
  `Matrix.natCard_centralizerGL_diag_zero_one_zmod_four`,
  `Matrix.natCard_similarityClass_diag_zero_one_zmod_four`:
  concrete order and similarity-class computations over `ZMod 4` and `ZMod 9`.

## References

* N. Bourbaki, *Algebra. I. Chapters 1–3*, Springer-Verlag, Berlin, 1998, ISBN 3-540-64243-9.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics, vol. 189,
  Springer-Verlag, New York, 1999, DOI `10.1007/978-1-4612-0525-8`.
* Catherine Falvey, Heewon Hah, William Sheppard, Brian Sittinger, Rico Vicente, *Enumerating
  Diagonalizable Matrices over $\mathbb{Z}_{p^k}$*, arXiv:2412.11358 (2024) (source licensed
  under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Diagonal Similarity Uniqueness over Local Commutative Rings -/

section LocalDiagonal

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Conjugating `Matrix.diagonal d` by the permutation matrix of `σ : Equiv.Perm ι` yields
`Matrix.diagonal (d ∘ σ)` over any commutative ring `R`. -/
theorem isConj_diagonal_comp_perm (d : ι → R) (σ : Equiv.Perm ι) :
    IsConj (Matrix.diagonal d) (Matrix.diagonal (d ∘ σ)) := by
  refine ⟨⟨σ.permMatrix R, σ⁻¹.permMatrix R, ?_, ?_⟩, ?_⟩
  · rw [← permMatrix_mul, inv_mul_cancel, permMatrix_one]
  · rw [← permMatrix_mul, mul_inv_cancel, permMatrix_one]
  · rw [SemiconjBy]
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul,
      PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply, Function.comp_apply]
    split_ifs with hij
    · simp [hij]
    · simp

/-- Over a commutative local ring `R`, two diagonal matrices `Matrix.diagonal d` and
`Matrix.diagonal d'` are conjugate under `GL ι R` if and only if `d' = d ∘ σ` for some
permutation `σ : Equiv.Perm ι`. -/
theorem isConj_diagonal_iff_exists_perm [IsLocalRing R] (d d' : ι → R) :
    IsConj (Matrix.diagonal d) (Matrix.diagonal d') ↔ ∃ σ : Equiv.Perm ι, d' = d ∘ σ := by
  constructor
  · rintro ⟨P, hP⟩
    have hdet : IsUnit (P : Matrix ι ι R).det := (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit
    have hex : ∃ σ : Equiv.Perm ι, IsUnit (∏ i : ι, (P : Matrix ι ι R) (σ i) i) := by
      by_contra hno
      push Not at hno
      have hmem : ∀ σ : Equiv.Perm ι,
          Equiv.Perm.sign σ • ∏ i : ι, (P : Matrix ι ι R) (σ i) i ∈
            IsLocalRing.maximalIdeal R := by
        intro σ
        rw [Units.smul_def, zsmul_eq_mul]
        exact (IsLocalRing.maximalIdeal R).mul_mem_left _
          ((IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr (hno σ)))
      have hdet_mem : (P : Matrix ι ι R).det ∈ IsLocalRing.maximalIdeal R := by
        rw [Matrix.det_apply]
        exact (IsLocalRing.maximalIdeal R).sum_mem fun σ _ ↦ hmem σ
      exact (IsLocalRing.mem_maximalIdeal _).mp hdet_mem hdet
    obtain ⟨σ, hσ⟩ := hex
    refine ⟨σ⁻¹, funext fun i ↦ ?_⟩
    have hunit : IsUnit ((P : Matrix ι ι R) i (σ⁻¹ i)) := by
      have hi := isUnit_of_dvd_unit
        (Finset.dvd_prod_of_mem (fun j ↦ (P : Matrix ι ι R) (σ j) j) (Finset.mem_univ (σ⁻¹ i))) hσ
      simpa using hi
    have hcomm := congr_fun₂ hP.eq i (σ⁻¹ i)
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hcomm
    have hmul : (P : Matrix ι ι R) i (σ⁻¹ i) * d (σ⁻¹ i) =
        (P : Matrix ι ι R) i (σ⁻¹ i) * d' i := by
      simpa [mul_comm] using hcomm
    exact (hunit.mul_right_inj.mp hmul).symm
  · rintro ⟨σ, rfl⟩
    exact isConj_diagonal_comp_perm d σ

/-- Over a commutative local ring `R`, if `A` is conjugate to both `Matrix.diagonal d` and
`Matrix.diagonal d'`, then `d' = d ∘ σ` for some permutation `σ : Equiv.Perm ι`. -/
theorem exists_perm_of_isConj_diagonal_of_isConj [IsLocalRing R] {A : Matrix ι ι R}
    {d d' : ι → R} (h : IsConj A (Matrix.diagonal d)) (h' : IsConj A (Matrix.diagonal d')) :
    ∃ σ : Equiv.Perm ι, d' = d ∘ σ :=
  (isConj_diagonal_iff_exists_perm d d').mp (h.symm.trans h')

/-- Over a commutative local ring `R`, conjugate diagonal matrices have the same multiset of
diagonal entries. -/
theorem diagMultiset_eq_of_isConj [IsLocalRing R] {d d' : ι → R}
    (h : IsConj (Matrix.diagonal d) (Matrix.diagonal d')) :
    (Finset.univ.val.map d : Multiset R) = Finset.univ.val.map d' := by
  obtain ⟨σ, rfl⟩ := (isConj_diagonal_iff_exists_perm d d').mp h
  refine (Multiset.map_eq_map_of_bij_of_nodup (d ∘ σ) d Finset.univ.nodup Finset.univ.nodup
    (fun i _ ↦ σ i) (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ hσ ↦ σ.injective hσ)
    (fun j _ ↦ ⟨σ⁻¹ j, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)).symm

/-- Over any commutative ring `R`, if two diagonal matrices have the same multiset of diagonal
entries, then they are conjugate under `GL ι R`. -/
theorem isConj_diagonal_of_diagMultiset_eq {d d' : ι → R}
    (h : (Finset.univ.val.map d : Multiset R) = Finset.univ.val.map d') :
    IsConj (Matrix.diagonal d) (Matrix.diagonal d') := by
  classical
  have hcard : ∀ c : R, Fintype.card {a : ι // d' a = c} = Fintype.card {b : ι // d b = c} := by
    intro c
    have hc := congrArg (Multiset.count c) h
    rw [Multiset.count_map, Multiset.count_map] at hc
    have hfilter : ∀ f : ι → R,
        Multiset.card (Finset.univ.val.filter fun a ↦ c = f a) =
          Fintype.card {a : ι // f a = c} := by
      intro f
      rw [Fintype.card_subtype, ← Finset.card_val]
      congr 1
      simp only [Finset.filter_val]
      congr 1
      ext a
      exact eq_comm
    rw [hfilter d, hfilter d'] at hc
    exact hc.symm
  let e : ∀ c : R, {a : ι // d' a = c} ≃ {b : ι // d b = c} :=
    fun c ↦ Fintype.equivOfCardEq (hcard c)
  refine (isConj_diagonal_comp_perm d (Equiv.ofFiberEquiv e)).trans ?_
  have hd' : d' = d ∘ Equiv.ofFiberEquiv e := by
    funext a
    exact (Equiv.ofFiberEquiv_map e a).symm
  rw [← hd']

/-- Over a commutative local ring `R`, two diagonal matrices are conjugate under `GL ι R` if and
only if their multisets of diagonal entries coincide. -/
theorem isConj_diagonal_iff_diagMultiset_eq [IsLocalRing R] (d d' : ι → R) :
    IsConj (Matrix.diagonal d) (Matrix.diagonal d') ↔
      (Finset.univ.val.map d : Multiset R) = Finset.univ.val.map d' :=
  ⟨diagMultiset_eq_of_isConj, isConj_diagonal_of_diagMultiset_eq⟩

/-- Sharpness witness: `ZMod 6` is not a local ring (since `2 + 3 = 5` is a unit whereas neither
`2` nor `3` is a unit). -/
theorem not_isLocalRing_zmod_six : ¬ IsLocalRing (ZMod 6) := by
  intro hloc
  have h5 : IsUnit ((2 : ZMod 6) + (3 : ZMod 6)) :=
    IsUnit.of_mul_eq_one (5 : ZMod 6) (by decide)
  have h2 : (2 : ZMod 6) ∈ nonunits (ZMod 6) := by
    rw [mem_nonunits_iff]
    intro hu
    have h0 : (2 : ZMod 6) * 3 = 0 := by decide
    have h3 : (3 : ZMod 6) = 0 := hu.mul_right_inj.mp (h0.trans (mul_zero _).symm)
    exact absurd h3 (by decide)
  have h3 : (3 : ZMod 6) ∈ nonunits (ZMod 6) := by
    rw [mem_nonunits_iff]
    intro hu
    have h0 : (3 : ZMod 6) * 2 = 0 := by decide
    have h2' : (2 : ZMod 6) = 0 := hu.mul_right_inj.mp (h0.trans (mul_zero _).symm)
    exact absurd h2' (by decide)
  exact (IsLocalRing.nonunits_add h2 h3) h5

/-- Sharpness counterexample over the non-local ring `ZMod 6`: `Matrix.diagonal ![2, 3]` and
`Matrix.diagonal ![5, 0]` are conjugate (both conjugate to `Matrix.of ![![2, 3], ![4, 3]]`), even
though no permutation sends `![2, 3]` to `![5, 0]`. -/
theorem isConj_diagonal_zmod_six_witness :
    IsConj (Matrix.diagonal (![(2 : ZMod 6), 3])) (Matrix.diagonal (![(5 : ZMod 6), 0])) ∧
      ¬ ∃ σ : Equiv.Perm (Fin 2), ![(5 : ZMod 6), 0] = ![(2 : ZMod 6), 3] ∘ σ := by
  let A : Matrix (Fin 2) (Fin 2) (ZMod 6) := Matrix.of ![![2, 3], ![4, 3]]
  let P : (Matrix (Fin 2) (Fin 2) (ZMod 6))ˣ :=
    ⟨Matrix.of ![![1, 3], ![2, 1]], Matrix.of ![![1, 3], ![4, 1]], by decide, by decide⟩
  let Q : (Matrix (Fin 2) (Fin 2) (ZMod 6))ˣ :=
    ⟨Matrix.of ![![1, 3], ![5, 2]], Matrix.of ![![4, 3], ![5, 5]], by decide, by decide⟩
  have hPA : IsConj (Matrix.diagonal (![(2 : ZMod 6), 3])) A :=
    ⟨P, by rw [SemiconjBy]; decide⟩
  have hAQ : IsConj A (Matrix.diagonal (![(5 : ZMod 6), 0])) :=
    ⟨Q⁻¹, by rw [SemiconjBy]; decide⟩
  refine ⟨hPA.trans hAQ, ?_⟩
  rintro ⟨σ, hσ⟩
  have h0 := congrFun hσ 0
  have hcases : σ 0 = 0 ∨ σ 0 = 1 := by
    rcases (by omega : (σ 0).val = 0 ∨ (σ 0).val = 1) with hval | hval
    · exact Or.inl (Fin.ext hval)
    · exact Or.inr (Fin.ext hval)
  rcases hcases with hσ0 | hσ0 <;>
    · rw [Function.comp_apply, hσ0] at h0
      exact absurd h0 (by decide)

end LocalDiagonal

/-! ### 2. Matrix Similarity Classes & Centralizer Orbit-Stabilizer -/

section SimilarityClass

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The similarity class of `A : Matrix ι ι R`, defined as its orbit under the conjugation action
of `ConjAct (GL ι R)`. -/
@[expose] def similarityClass (A : Matrix ι ι R) : Set (Matrix ι ι R) :=
  MulAction.orbit (ConjAct (GL ι R)) A

/-- Definitional unfolding of `Matrix.similarityClass`. -/
theorem similarityClass_def (A : Matrix ι ι R) :
    Matrix.similarityClass A = MulAction.orbit (ConjAct (GL ι R)) A :=
  rfl

/-- A matrix `B` lies in `Matrix.similarityClass A` if and only if `IsConj A B`. -/
@[simp, grind =]
theorem mem_similarityClass_iff {A B : Matrix ι ι R} :
    B ∈ Matrix.similarityClass A ↔ IsConj A B := by
  rw [similarityClass_def, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨ConjAct.ofConjAct g, ?_⟩
    rw [SemiconjBy, ← hg, ConjAct.units_smul_def, Matrix.mul_assoc]
    simp
  · rintro ⟨u, hu⟩
    refine ⟨ConjAct.toConjAct u, ?_⟩
    rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, hu.eq, Matrix.mul_assoc]
    simp

/-- Every matrix belongs to its own similarity class. -/
theorem mem_similarityClass_self (A : Matrix ι ι R) : A ∈ Matrix.similarityClass A :=
  mem_similarityClass_iff.mpr (IsConj.refl A)

/-- Two matrices have the same similarity class if and only if they are conjugate. -/
theorem similarityClass_eq_iff {A B : Matrix ι ι R} :
    Matrix.similarityClass A = Matrix.similarityClass B ↔ IsConj A B := by
  constructor
  · intro h
    have hB : B ∈ Matrix.similarityClass A := h ▸ mem_similarityClass_self B
    exact mem_similarityClass_iff.mp hB
  · intro h
    ext C
    simp only [mem_similarityClass_iff]
    exact ⟨fun hAC ↦ h.symm.trans hAC, fun hBC ↦ h.trans hBC⟩

/-- The general-linear centralizer of `A : Matrix ι ι R` in `GL ι R`, consisting of invertible
matrices commuting with `A`. -/
@[expose] def centralizerGL (A : Matrix ι ι R) : Subgroup (GL ι R) where
  carrier := {P : GL ι R | (P : Matrix ι ι R) * A = A * (P : Matrix ι ι R)}
  mul_mem' {P Q} hP hQ := by
    simp only [Set.mem_ofPred_eq, GeneralLinearGroup.coe_mul] at hP hQ ⊢
    rw [Matrix.mul_assoc, hQ, ← Matrix.mul_assoc, hP, Matrix.mul_assoc]
  one_mem' := by simp
  inv_mem' {P} hP := by
    simp only [Set.mem_ofPred_eq] at hP ⊢
    have hinv : (↑P⁻¹ : Matrix ι ι R) * (P : Matrix ι ι R) = 1 := by simp
    have hinv' : (P : Matrix ι ι R) * (↑P⁻¹ : Matrix ι ι R) = 1 := by simp
    calc
      (↑P⁻¹ : Matrix ι ι R) * A =
          (↑P⁻¹ : Matrix ι ι R) * (A * ((P : Matrix ι ι R) * (↑P⁻¹ : Matrix ι ι R))) := by
        rw [hinv', Matrix.mul_one]
      _ = (↑P⁻¹ : Matrix ι ι R) * ((A * (P : Matrix ι ι R)) * (↑P⁻¹ : Matrix ι ι R)) := by
        rw [Matrix.mul_assoc]
      _ = (↑P⁻¹ : Matrix ι ι R) * (((P : Matrix ι ι R) * A) * (↑P⁻¹ : Matrix ι ι R)) := by
        rw [hP]
      _ = ((↑P⁻¹ : Matrix ι ι R) * (P : Matrix ι ι R)) * (A * (↑P⁻¹ : Matrix ι ι R)) := by
        simp only [Matrix.mul_assoc]
      _ = A * (↑P⁻¹ : Matrix ι ι R) := by rw [hinv, Matrix.one_mul]

/-- Definitional unfolding of the underlying set of `Matrix.centralizerGL`. -/
theorem centralizerGL_def (A : Matrix ι ι R) :
    (Matrix.centralizerGL A : Set (GL ι R)) =
      {P : GL ι R | (P : Matrix ι ι R) * A = A * (P : Matrix ι ι R)} :=
  rfl

/-- An invertible matrix `P : GL ι R` belongs to `Matrix.centralizerGL A` if and only if
`(P : Matrix ι ι R) * A = A * (P : Matrix ι ι R)`. -/
@[simp, grind =]
theorem mem_centralizerGL_iff {A : Matrix ι ι R} {P : GL ι R} :
    P ∈ Matrix.centralizerGL A ↔ (P : Matrix ι ι R) * A = A * (P : Matrix ι ι R) :=
  Iff.rfl

private noncomputable def centralizerGLEquivStabilizer (A : Matrix ι ι R) :
    Matrix.centralizerGL A ≃ MulAction.stabilizer (ConjAct (GL ι R)) A where
  toFun P := ⟨ConjAct.toConjAct P.val, by
    rw [MulAction.mem_stabilizer_iff, ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct,
      mem_centralizerGL_iff.mp P.property, Matrix.mul_assoc]
    simp⟩
  invFun g := ⟨ConjAct.ofConjAct g.val, by
    rw [mem_centralizerGL_iff]
    let u : GL ι R := ConjAct.ofConjAct g.val
    have hsmul : (u : Matrix ι ι R) * A * (↑u⁻¹ : Matrix ι ι R) = A := by
      simpa [u, ConjAct.units_smul_def] using MulAction.mem_stabilizer_iff.mp g.property
    calc
      (u : Matrix ι ι R) * A =
          (u : Matrix ι ι R) * A * ((↑u⁻¹ : Matrix ι ι R) * (u : Matrix ι ι R)) := by simp
      _ = ((u : Matrix ι ι R) * A * (↑u⁻¹ : Matrix ι ι R)) * (u : Matrix ι ι R) := by
        simp only [Matrix.mul_assoc]
      _ = A * (u : Matrix ι ι R) := by rw [hsmul]⟩
  left_inv P := Subtype.ext rfl
  right_inv g := Subtype.ext rfl

/-- Orbit-stabilizer cardinality identity for matrix similarity over any commutative ring:
`|similarityClass A| * |centralizerGL A| = |GL ι R|`. -/
theorem natCard_similarityClass_mul_natCard_centralizerGL (A : Matrix ι ι R) :
    Nat.card (Matrix.similarityClass A) * Nat.card (Matrix.centralizerGL A) =
      Nat.card (GL ι R) := by
  have heq : Matrix.similarityClass A × Matrix.centralizerGL A ≃ GL ι R :=
    (Equiv.prodCongr (Equiv.refl _) (centralizerGLEquivStabilizer A)).trans
      ((MulAction.orbitProdStabilizerEquivGroup (ConjAct (GL ι R)) A).trans
        ConjAct.ofConjAct.toEquiv)
  rw [← Nat.card_prod, Nat.card_congr heq]

/-- The order of the centralizer `Matrix.centralizerGL A` divides the order of `GL ι R`. -/
theorem natCard_centralizerGL_dvd_natCard_GL (A : Matrix ι ι R) :
    Nat.card (Matrix.centralizerGL A) ∣ Nat.card (GL ι R) :=
  ⟨Nat.card (Matrix.similarityClass A),
    by rw [mul_comm]; exact (natCard_similarityClass_mul_natCard_centralizerGL A).symm⟩

/-- Over a finite commutative ring `R`, the cardinality of the similarity class of `A` equals
`Nat.card (GL ι R) / Nat.card (Matrix.centralizerGL A)`. -/
theorem natCard_similarityClass_eq_div [Finite R] (A : Matrix ι ι R) :
    Nat.card (Matrix.similarityClass A) =
      Nat.card (GL ι R) / Nat.card (Matrix.centralizerGL A) := by
  have hne : Nonempty (Matrix.centralizerGL A) := ⟨⟨1, (Matrix.centralizerGL A).one_mem⟩⟩
  have hpos : 0 < Nat.card (Matrix.centralizerGL A) := Nat.card_pos
  exact Nat.eq_div_of_mul_eq_left hpos.ne'
    (natCard_similarityClass_mul_natCard_centralizerGL A)

end SimilarityClass

/-! ### 3. Reduction Modulo `p` and Order of `GL_n(ZMod (p ^ k))` -/

namespace GeneralLinearGroup

section PrimePowerOrder

/-- Entrywise reduction modulo `p` on `GL ι (ZMod (p ^ k))` for `1 ≤ k`. -/
@[expose] def zmodCastHom (ι : Type*) [Fintype ι] [DecidableEq ι] (p : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    GL ι (ZMod (p ^ k)) →* GL ι (ZMod p) :=
  map (ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hk)) (ZMod p))

/-- Definitional unfolding of `Matrix.GeneralLinearGroup.zmodCastHom`. -/
theorem zmodCastHom_def (ι : Type*) [Fintype ι] [DecidableEq ι] (p : ℕ) {k : ℕ}
    (hk : 1 ≤ k) :
    zmodCastHom ι p hk =
      map (ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hk)) (ZMod p)) :=
  rfl

/-- Entrywise evaluation of `Matrix.GeneralLinearGroup.zmodCastHom`. -/
@[simp, grind =]
theorem zmodCastHom_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {p k : ℕ} {hk : 1 ≤ k}
    (g : GL ι (ZMod (p ^ k))) (i j : ι) :
    zmodCastHom ι p hk g i j = ZMod.cast (g i j) :=
  rfl

/-- For a prime `p` and `1 ≤ k`, reduction modulo `p` from `GL ι (ZMod (p ^ k))` to
`GL ι (ZMod p)` is surjective. -/
theorem zmodCastHom_surjective (ι : Type*) [Fintype ι] [DecidableEq ι] (p : ℕ) {k : ℕ}
    [Fact p.Prime] (hk : 1 ≤ k) : Function.Surjective (zmodCastHom ι p hk) := by
  intro g
  let φ : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hk)) (ZMod p)
  let M : Matrix ι ι (ZMod (p ^ k)) := Matrix.of fun i j ↦ ((g i j).val : ZMod (p ^ k))
  have hMmap : M.map φ = (g : Matrix ι ι (ZMod p)) := by
    ext i j
    simp only [M, Matrix.map_apply, Matrix.of_apply, φ, map_natCast, ZMod.natCast_zmod_val]
  have hdet_ne : φ M.det ≠ 0 := by
    have hdet_eq : φ M.det = (M.map φ).det := by
      rw [← RingHom.mapMatrix_apply, RingHom.map_det]
    rw [hdet_eq, hMmap]
    exact g.det_ne_zero
  have hdet_unit : IsUnit M.det :=
    (ZMod.isUnit_prime_pow_iff_castHom_ne_zero p k (Nat.ne_of_gt hk) M.det).mpr hdet_ne
  refine ⟨mk'' M hdet_unit, ext fun i j ↦ ?_⟩
  rw [zmodCastHom_apply, ← ZMod.castHom_apply (h := dvd_pow_self p (Nat.ne_of_gt hk)) (R := ZMod p)]
  change φ (((mk'' M hdet_unit : GL ι (ZMod (p ^ k))) : Matrix ι ι (ZMod (p ^ k))) i j) = _
  rw [val_mk'']
  exact congr_fun₂ hMmap i j

/-- Over `ZMod (p ^ k)` with `p` prime and `1 ≤ k`, every matrix of the form `1 + p * A` has
invertible determinant. -/
theorem isUnit_det_one_add_p_mul (ι : Type*) [Fintype ι] [DecidableEq ι] (p : ℕ) {k : ℕ}
    [Fact p.Prime] (hk : 1 ≤ k) (A : Matrix ι ι (ZMod (p ^ (k - 1)))) :
    IsUnit (1 + A.map fun x ↦ (p : ZMod (p ^ k)) * (x.val : ZMod (p ^ k))).det := by
  let φ : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hk)) (ZMod p)
  let B : Matrix ι ι (ZMod (p ^ k)) :=
    1 + A.map fun x ↦ (p : ZMod (p ^ k)) * (x.val : ZMod (p ^ k))
  have hBmap : B.map φ = 1 := by
    ext i j
    simp only [B, Matrix.map_apply, Matrix.add_apply, map_add, map_mul, map_natCast,
      ZMod.natCast_self, zero_mul, add_zero]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hdet_ne : φ B.det ≠ 0 := by
    have hdet_eq : φ B.det = (B.map φ).det := by
      rw [← RingHom.mapMatrix_apply, RingHom.map_det]
    rw [hdet_eq, hBmap, Matrix.det_one]
    exact one_ne_zero
  exact (ZMod.isUnit_prime_pow_iff_castHom_ne_zero p k (Nat.ne_of_gt hk) B.det).mpr hdet_ne

/-- Every matrix unit `1 + p * A` lies in the kernel of `zmodCastHom ι p hk`. -/
theorem mem_ker_mk_one_add_p_mul (ι : Type*) [Fintype ι] [DecidableEq ι] (p : ℕ) {k : ℕ}
    [Fact p.Prime] (hk : 1 ≤ k) (A : Matrix ι ι (ZMod (p ^ (k - 1)))) :
    mk'' (1 + A.map fun x ↦ (p : ZMod (p ^ k)) * (x.val : ZMod (p ^ k)))
      (isUnit_det_one_add_p_mul ι p hk A) ∈ (zmodCastHom ι p hk).ker := by
  rw [MonoidHom.mem_ker]
  refine ext fun i j ↦ ?_
  let φ : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hk)) (ZMod p)
  rw [zmodCastHom_apply]
  change (ZMod.cast (((mk'' _ _ : GL ι (ZMod (p ^ k))) : Matrix ι ι (ZMod (p ^ k))) i j) :
    ZMod p) = (1 : Matrix ι ι (ZMod p)) i j
  rw [val_mk'', Matrix.add_apply, Matrix.map_apply,
    ← ZMod.castHom_apply (h := dvd_pow_self p (Nat.ne_of_gt hk)) (R := ZMod p)]
  change φ _ = _
  simp only [map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero]
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private theorem zmod_mul_div_p_of_cast_eq_zero (p : ℕ) {k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {y : ZMod (p ^ k)} (hy : (ZMod.cast y : ZMod p) = 0) :
    (p : ZMod (p ^ k)) * (((y.val / p : ℕ) : ZMod (p ^ (k - 1))).val : ZMod (p ^ k)) = y := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ k) := ⟨(pow_pos hp_pos k).ne'⟩
  have : NeZero (p ^ (k - 1)) := ⟨(pow_pos hp_pos (k - 1)).ne'⟩
  have hp_dvd : p ∣ y.val := by
    rw [ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at hy
    exact hy
  have hy_lt : y.val / p < p ^ (k - 1) := by
    refine Nat.div_lt_of_lt_mul ?_
    calc
      y.val < p ^ k := y.val_lt
      _ = p ^ (k - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hk]
      _ = p * p ^ (k - 1) := mul_comm _ _
  rw [ZMod.val_natCast_of_lt hy_lt, ← Nat.cast_mul, Nat.mul_div_cancel' hp_dvd,
    ZMod.natCast_zmod_val]

private theorem zmod_p_mul_div_p (p : ℕ) {k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (x : ZMod (p ^ (k - 1))) :
    (((p : ZMod (p ^ k)) * (x.val : ZMod (p ^ k))).val / p : ZMod (p ^ (k - 1))) = x := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ (k - 1)) := ⟨(pow_pos hp_pos (k - 1)).ne'⟩
  have : NeZero (p ^ k) := ⟨(pow_pos hp_pos k).ne'⟩
  have hlt : p * x.val < p ^ k := by
    calc
      p * x.val < p * p ^ (k - 1) := Nat.mul_lt_mul_of_pos_left x.val_lt hp_pos
      _ = p ^ k := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hk]
  rw [← Nat.cast_mul, ZMod.val_natCast_of_lt hlt, Nat.mul_div_right _ hp_pos,
    ZMod.natCast_zmod_val]

/-- For a prime `p` and `1 ≤ k`, the kernel of `zmodCastHom ι p hk : GL ι (ZMod (p ^ k)) →*
GL ι (ZMod p)` is in explicit bijection with `Matrix ι ι (ZMod (p ^ (k - 1)))`. -/
@[expose] noncomputable def kerZModCastHomEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] (p : ℕ)
    {k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) :
    (zmodCastHom ι p hk).ker ≃ Matrix ι ι (ZMod (p ^ (k - 1))) where
  toFun g := Matrix.of fun i j ↦
    ((((((g : GL ι (ZMod (p ^ k))) i j -
      (1 : Matrix ι ι (ZMod (p ^ k))) i j).val / p : ℕ) : ZMod (p ^ (k - 1)))))
  invFun A :=
    ⟨mk'' (1 + A.map fun x ↦ (p : ZMod (p ^ k)) * (x.val : ZMod (p ^ k)))
        (isUnit_det_one_add_p_mul ι p hk A),
      mem_ker_mk_one_add_p_mul ι p hk A⟩
  left_inv g := by
    apply Subtype.ext
    refine ext fun i j ↦ ?_
    change ((mk'' _ _ : GL ι (ZMod (p ^ k))) : Matrix ι ι (ZMod (p ^ k))) i j =
      (g.val : Matrix ι ι (ZMod (p ^ k))) i j
    rw [val_mk'']
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.of_apply]
    set y : ZMod (p ^ k) :=
      (g.val : Matrix ι ι (ZMod (p ^ k))) i j - (1 : Matrix ι ι (ZMod (p ^ k))) i j
    have hy0 : (ZMod.cast y : ZMod p) = 0 := by
      have hmem : (zmodCastHom ι p hk g.val : Matrix ι ι (ZMod p)) i j =
          (1 : Matrix ι ι (ZMod p)) i j :=
        congr_fun₂ (congrArg (fun x : GL ι (ZMod p) ↦ (x : Matrix ι ι (ZMod p)))
          (MonoidHom.mem_ker.mp g.property)) i j
      have h1cast : (ZMod.cast ((1 : Matrix ι ι (ZMod (p ^ k))) i j) : ZMod p) =
          (1 : Matrix ι ι (ZMod p)) i j := by
        by_cases hij : i = j
        · simp [Matrix.one_apply, hij, ZMod.cast_one (dvd_pow_self p (Nat.ne_of_gt hk))]
        · simp [hij]
      have hcast : ZMod.cast y =
          (ZMod.cast ((g.val : Matrix ι ι (ZMod (p ^ k))) i j) : ZMod p) -
            (ZMod.cast ((1 : Matrix ι ι (ZMod (p ^ k))) i j) : ZMod p) := by
        simpa [y] using (ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hk)) (ZMod p)).map_sub
          ((g.val : Matrix ι ι (ZMod (p ^ k))) i j) ((1 : Matrix ι ι (ZMod (p ^ k))) i j)
      rw [hcast, show (ZMod.cast ((g.val : Matrix ι ι (ZMod (p ^ k))) i j) : ZMod p) =
        (1 : Matrix ι ι (ZMod p)) i j from hmem, h1cast, sub_self]
    rw [zmod_mul_div_p_of_cast_eq_zero p hk hy0]
    simp [y]
  right_inv A := by
    ext i j
    change ((((mk'' _ _ : GL ι (ZMod (p ^ k))) : Matrix ι ι (ZMod (p ^ k))) i j -
      (1 : Matrix ι ι (ZMod (p ^ k))) i j).val / p : ℕ) = A i j
    rw [val_mk'', Matrix.add_apply, Matrix.map_apply, add_sub_cancel_left]
    exact zmod_p_mul_div_p p hk (A i j)

/-- Definitional unfolding of `Matrix.GeneralLinearGroup.kerZModCastHomEquiv`. -/
theorem kerZModCastHomEquiv_def (ι : Type*) [Fintype ι] [DecidableEq ι] (p : ℕ)
    {k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) :
    ⇑(kerZModCastHomEquiv ι p hk) = fun g : (zmodCastHom ι p hk).ker ↦ Matrix.of fun i j ↦
      ((((((g : GL ι (ZMod (p ^ k))) i j -
        (1 : Matrix ι ι (ZMod (p ^ k))) i j).val / p : ℕ) : ZMod (p ^ (k - 1))))) :=
  rfl

/-- Entrywise evaluation of `Matrix.GeneralLinearGroup.kerZModCastHomEquiv`. -/
@[simp, grind =]
theorem kerZModCastHomEquiv_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {p k : ℕ}
    [Fact p.Prime] {hk : 1 ≤ k} (g : (zmodCastHom ι p hk).ker) (i j : ι) :
    kerZModCastHomEquiv ι p hk g i j =
      (((((g : GL ι (ZMod (p ^ k))) i j - if i = j then 1 else 0).val / p : ℕ) :
        ZMod (p ^ (k - 1)))) := by
  rw [kerZModCastHomEquiv_def]
  simp [Matrix.one_apply]

/-- Matrix representation of the inverse of `Matrix.GeneralLinearGroup.kerZModCastHomEquiv`. -/
@[simp, grind =]
theorem coe_kerZModCastHomEquiv_symm {ι : Type*} [Fintype ι] [DecidableEq ι] {p k : ℕ}
    [Fact p.Prime] {hk : 1 ≤ k} (A : Matrix ι ι (ZMod (p ^ (k - 1)))) :
    (((kerZModCastHomEquiv ι p hk).symm A : GL ι (ZMod (p ^ k))) :
      Matrix ι ι (ZMod (p ^ k))) =
      1 + A.map fun x ↦ (p : ZMod (p ^ k)) * (x.val : ZMod (p ^ k)) :=
  rfl

/-- The kernel of reduction modulo `p` from `GL ι (ZMod (p ^ k))` to `GL ι (ZMod p)` has order
`p ^ (Fintype.card ι ^ 2 * (k - 1))`. -/
theorem natCard_ker_zmodCastHom (ι : Type*) [Fintype ι] [DecidableEq ι] (p : ℕ) {k : ℕ}
    [Fact p.Prime] (hk : 1 ≤ k) :
    Nat.card (zmodCastHom ι p hk).ker = p ^ (Fintype.card ι ^ 2 * (k - 1)) := by
  rw [Nat.card_congr (kerZModCastHomEquiv ι p hk), Matrix.card_matrix, Nat.card_zmod,
    Nat.card_eq_fintype_card, ← pow_mul, ← pow_two, mul_comm (k - 1)]

/-- Order of `GL ι (ZMod (p ^ k))` for any finite index type `ι`, prime `p`, and `1 ≤ k`:
`|GL ι (ZMod (p ^ k))| = p ^ (|ι|^2 * (k - 1)) * ∏ i : Fin |ι|, (p^|ι| - p^i)`. -/
theorem natCard_zmod_prime_pow (ι : Type*) [Fintype ι] [DecidableEq ι] (p k : ℕ)
    [Fact p.Prime] (hk : 1 ≤ k) :
    Nat.card (GL ι (ZMod (p ^ k))) =
      p ^ (Fintype.card ι ^ 2 * (k - 1)) *
        ∏ i : Fin (Fintype.card ι), (p ^ Fintype.card ι - p ^ (i : ℕ)) := by
  have hmul := Subgroup.card_ker_mul_card_of_surjective (zmodCastHom_surjective ι p hk)
  have heq : GL ι (ZMod p) ≃* GL (Fin (Fintype.card ι)) (ZMod p) :=
    Units.mapEquiv (Matrix.reindexAlgEquiv (ZMod p) (ZMod p) (Fintype.equivFin ι)).toMulEquiv
  have hGLp : Nat.card (GL ι (ZMod p)) =
      ∏ i : Fin (Fintype.card ι), (p ^ Fintype.card ι - p ^ (i : ℕ)) := by
    rw [Nat.card_congr heq.toEquiv, Matrix.card_GL_field, ZMod.card]
  rw [← hmul, natCard_ker_zmodCastHom, hGLp]

/-- Order of `GL (Fin n) (ZMod (p ^ k))` for any `n : ℕ`, prime `p`, and `1 ≤ k`. -/
theorem natCard_fin_zmod_prime_pow (n p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    Nat.card (GL (Fin n) (ZMod (p ^ k))) =
      p ^ (n ^ 2 * (k - 1)) * ∏ i : Fin n, (p ^ n - p ^ (i : ℕ)) := by
  have h := natCard_zmod_prime_pow (Fin n) p k hk
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ p ^ Fintype.card (Fin n) - p ^ i),
    Fintype.card_fin] at h
  rwa [Fin.prod_univ_eq_prod_range (fun i ↦ p ^ n - p ^ i)]

/-- Order of `GL (Fin n) (ZMod (p ^ k))` indexed over `Finset.Icc 1 n`. -/
theorem natCard_fin_zmod_prime_pow_Icc (n p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    Nat.card (GL (Fin n) (ZMod (p ^ k))) =
      p ^ (n ^ 2 * (k - 1)) * ∏ l ∈ Finset.Icc 1 n, (p ^ n - p ^ (l - 1)) := by
  rw [natCard_fin_zmod_prime_pow n p k hk, Fin.prod_univ_eq_prod_range (fun i ↦ p ^ n - p ^ i)]
  congr 1
  refine Finset.prod_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos i, hi⟩
  · intro a _ b _ hab
    omega
  · intro l hl
    rw [Finset.mem_Icc] at hl
    exact ⟨l - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _
    simp

/-- Concrete witness: `|GL₂(ZMod 4)| = 96`. -/
theorem natCard_GL_fin_two_zmod_four :
    Nat.card (GL (Fin 2) (ZMod 4)) = 96 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa [Fin.prod_univ_two] using natCard_fin_zmod_prime_pow 2 2 2 (by decide)

/-- Concrete witness: `|GL₂(ZMod 9)| = 3888`. -/
theorem natCard_GL_fin_two_zmod_nine :
    Nat.card (GL (Fin 2) (ZMod 9)) = 3888 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  simpa [Fin.prod_univ_two] using natCard_fin_zmod_prime_pow 2 3 2 (by decide)

end PrimePowerOrder

end GeneralLinearGroup

/-! ### 4. Concrete Similarity Class Witness over `ZMod 4` -/

section ZModFourWitness

/-- The centralizer of `Matrix.diagonal ![(0 : ZMod 4), 1]` in `GL₂(ZMod 4)` consists of the
invertible diagonal matrices and has cardinality `4`. -/
theorem natCard_centralizerGL_diag_zero_one_zmod_four :
    Nat.card (Matrix.centralizerGL (Matrix.diagonal ![(0 : ZMod 4), 1])) = 4 := by
  let D : Matrix (Fin 2) (Fin 2) (ZMod 4) := Matrix.diagonal ![(0 : ZMod 4), 1]
  have h01 : ∀ P : Matrix.centralizerGL D,
      (P.val : Matrix (Fin 2) (Fin 2) (ZMod 4)) 0 1 = 0 := by
    intro P
    have h := congr_fun₂ (mem_centralizerGL_iff.mp P.property) 0 1
    simpa [D] using h
  have h10 : ∀ P : Matrix.centralizerGL D,
      (P.val : Matrix (Fin 2) (Fin 2) (ZMod 4)) 1 0 = 0 := by
    intro P
    have h := congr_fun₂ (mem_centralizerGL_iff.mp P.property) 1 0
    simpa [D] using h.symm
  have hmul_inv : ∀ P : GL (Fin 2) (ZMod 4),
      (P : Matrix (Fin 2) (Fin 2) (ZMod 4)) * (↑P⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod 4)) = 1 :=
    fun P ↦ by simp
  have hinv_mul : ∀ P : GL (Fin 2) (ZMod 4),
      (↑P⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod 4)) * (P : Matrix (Fin 2) (Fin 2) (ZMod 4)) = 1 :=
    fun P ↦ by simp
  let e : Matrix.centralizerGL D ≃ (ZMod 4)ˣ × (ZMod 4)ˣ :=
    { toFun := fun P ↦
        (⟨(P.val : Matrix (Fin 2) (Fin 2) (ZMod 4)) 0 0,
            (↑P.val⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod 4)) 0 0, by
            have hm := congr_fun₂ (hmul_inv P.val) 0 0
            rw [Matrix.mul_apply, Fin.sum_univ_two, h01 P, zero_mul, add_zero] at hm
            simpa using hm, by
            have hm := congr_fun₂ (hinv_mul P.val) 0 0
            rw [Matrix.mul_apply, Fin.sum_univ_two, h10 P, mul_zero, add_zero] at hm
            simpa using hm⟩,
         ⟨(P.val : Matrix (Fin 2) (Fin 2) (ZMod 4)) 1 1,
            (↑P.val⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod 4)) 1 1, by
            have hm := congr_fun₂ (hmul_inv P.val) 1 1
            rw [Matrix.mul_apply, Fin.sum_univ_two, h10 P, zero_mul, zero_add] at hm
            simpa using hm, by
            have hm := congr_fun₂ (hinv_mul P.val) 1 1
            rw [Matrix.mul_apply, Fin.sum_univ_two, h01 P, mul_zero, zero_add] at hm
            simpa using hm⟩)
      invFun := fun uv ↦
        ⟨⟨Matrix.diagonal ![uv.1.val, uv.2.val], Matrix.diagonal ![uv.1.inv, uv.2.inv],
          by ext i j; fin_cases i <;> fin_cases j <;> simp,
          by ext i j; fin_cases i <;> fin_cases j <;> simp⟩,
         by
          rw [mem_centralizerGL_iff]
          ext i j; fin_cases i <;> fin_cases j <;> simp [D, mul_comm]⟩
      left_inv := fun P ↦ by
        apply Subtype.ext
        apply GeneralLinearGroup.ext
        intro i j
        fin_cases i <;> fin_cases j <;> simp [h01 P, h10 P]
      right_inv := fun uv ↦ by ext <;> simp }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  decide

/-- Concrete witness combining orbit-stabilizer and the order of `GL₂(ZMod 4)`: the similarity
class of `Matrix.diagonal ![(0 : ZMod 4), 1]` in `M₂(ZMod 4)` has cardinality `24`. -/
theorem natCard_similarityClass_diag_zero_one_zmod_four :
    Nat.card (Matrix.similarityClass (Matrix.diagonal ![(0 : ZMod 4), 1])) = 24 := by
  rw [natCard_similarityClass_eq_div, GeneralLinearGroup.natCard_GL_fin_two_zmod_four,
    natCard_centralizerGL_diag_zero_one_zmod_four]

end ZModFourWitness

end Matrix
