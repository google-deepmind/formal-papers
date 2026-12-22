module

public import Mathlib.LinearAlgebra.Unimodular
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Localization.LocalizationLocalization

import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Ideal.Int
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.LinearAlgebra.Matrix.IdealEntries
import TauCeti.RingTheory.LocalRing.Module
import TauCeti.RingTheory.LocalRing.Residue

/-!
# Jacobson Matrix Perturbations and the Projective Nakayama Lemma

This module develops block Schur-complement invertibility of identity perturbations over the
Jacobson radical of an arbitrary (not necessarily commutative) ring, the projective Nakayama lemma
without finite-generation hypotheses, the flat non-projective counterexample of $\mathbb{Q}$ over
$\mathbb{Z}_{(2)}$, and concrete witnesses plus rank-one splitting for unimodular elements.

## Main declarations

- `Matrix.isUnit_one_sub_of_mem_jacobson`, `Matrix.isUnit_one_add_of_mem_jacobson`,
  `Matrix.isUnit_of_one_sub_mem_jacobson`, `Matrix.isUnit_of_one_sub_diag_mem_jacobson`,
  `Matrix.isUnit_of_not_isUnit_one_sub_diag`: invertibility of `1 - A`, `1 + A`, and matrices
  congruent to `1` modulo `Ring.jacobson R`.
- `Matrix.eq_zero_of_vecMul_eq_self_of_mem_jacobson`,
  `Matrix.eq_zero_of_vecMul_eq_of_mem_jacobson`,
  `Matrix.vecMul_eq_self_iff_eq_zero_of_mem_jacobson`,
  `Matrix.eq_zero_of_mulVec_eq_self_of_mem_jacobson`,
  `Matrix.eq_zero_of_mulVec_eq_of_mem_jacobson`,
  `Matrix.mulVec_eq_self_iff_eq_zero_of_mem_jacobson`: vanishing of fixed row and column vectors of
  a square matrix with entries in `Ring.jacobson R`.
- `Module.Projective.subsingleton_of_smul_top_eq_top`,
  `Module.Projective.eq_top_of_sup_smul_top_eq_top`,
  `Module.Projective.eq_top_of_isCompl_of_sup_smul_top_eq_top`: the projective Nakayama lemma for
  two-sided ideals contained in `Ring.jacobson R` without finite generation.
- `Module.Projective.jacobson_smul_top_eq_top_iff`,
  `Module.Projective.jacobson_smul_top_lt_top`,
  `Module.Projective.eq_top_of_sup_jacobson_smul_top_eq_top`,
  `Module.Projective.eq_top_of_isCompl_of_sup_jacobson_smul_top_eq_top`,
  `Module.Projective.maximalIdeal_smul_top_eq_top_iff`,
  `Module.Projective.maximalIdeal_smul_top_lt_top`: specializations to `Ring.jacobson R` and
  `IsLocalRing.maximalIdeal R`.
- `Module.Projective.flat_rat_localization_atPrime_span_two_int`,
  `Module.Projective.jacobson_smul_top_rat_localization_atPrime_span_two_int`,
  `Module.Projective.maximalIdeal_smul_top_rat_localization_atPrime_span_two_int`,
  `Module.Projective.not_projective_rat_localization_atPrime_span_two_int`,
  `Module.Projective.flat_and_jacobson_smul_top_eq_top_and_not_projective_rat`: sharpness of
  projectivity in the projective Nakayama lemma witnessed by $\mathbb{Q}$ over $\mathbb{Z}_{(2)}$.
- `Module.Projective.notMem_jacobson_smul_top_of_isUnimodular`,
  `Module.Projective.isUnimodular_one_two_localization_atPrime_span_two_int`,
  `Module.Projective.not_isUnimodular_two_two_localization_atPrime_span_two_int`: noncommutative
  unimodular exclusion from `Ring.jacobson R • ⊤` and concrete separating witnesses over
  $\mathbb{Z}_{(2)}$ (using `TauCeti`'s `Module.isUnimodular_iff_notMem_maximalIdeal_smul_top`).
- `Module.Projective.spanSingletonEquivOfApplyEqOne`,
  `Module.Projective.free_span_singleton_of_apply_eq_one`,
  `Module.Projective.isCompl_span_singleton_ker_of_apply_eq_one`,
  `Module.Projective.free_and_exists_isCompl_of_isUnimodular`: rank-one freeness of `R ∙ x` and
  direct-sum complementation `P = (R ∙ x) ⊕ ker φ` whenever `φ x = 1`.
-/

public section

/-!
### 1. Jacobson Matrix Perturbations
-/

section JacobsonMatrix

variable {R : Type*} [Ring R]

namespace Matrix

/-- Noncommutative block LDU induction step: if `1 - S` is invertible for every `n × n` matrix `S`
with entries in `Ring.jacobson R`, then `1 - A` is invertible for every `(Fin 1 ⊕ Fin n)`-indexed
matrix `A` with entries in `Ring.jacobson R`. -/
private theorem isUnit_one_sub_fin_one_sum_of_mem_jacobson {n : ℕ}
    (ih : ∀ S : Matrix (Fin n) (Fin n) R, (∀ i j, S i j ∈ Ring.jacobson R) → IsUnit (1 - S))
    (A : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) R)
    (hA : ∀ i j, A i j ∈ Ring.jacobson R) : IsUnit (1 - A) := by
  have hu_unit : IsUnit (1 - A (Sum.inl 0) (Sum.inl 0)) := by
    have hmem : -A (Sum.inl 0) (Sum.inl 0) ∈ Ring.jacobson R :=
      (Ring.jacobson R).neg_mem (hA (Sum.inl 0) (Sum.inl 0))
    simpa [sub_eq_add_neg] using
      TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hmem 1
  obtain ⟨u, hu⟩ := hu_unit
  let U₁₁ : Matrix (Fin 1) (Fin 1) R := of fun _ _ ↦ (u : R)
  let U₁₁_inv : Matrix (Fin 1) (Fin 1) R := of fun _ _ ↦ (↑u⁻¹ : R)
  have hU₁₁_mul : U₁₁ * U₁₁_inv = 1 := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [U₁₁, U₁₁_inv, Matrix.mul_apply]
  have hU₁₁_inv_mul : U₁₁_inv * U₁₁ = 1 := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [U₁₁, U₁₁_inv, Matrix.mul_apply]
  let b : Matrix (Fin 1) (Fin n) R := -A.toBlocks₁₂
  let c : Matrix (Fin n) (Fin 1) R := -A.toBlocks₂₁
  let A' : Matrix (Fin n) (Fin n) R := A.toBlocks₂₂
  let S : Matrix (Fin n) (Fin n) R := A' + c * U₁₁_inv * b
  have hS_mem : ∀ i j : Fin n, S i j ∈ Ring.jacobson R := fun i j ↦ by
    have hb : ∀ k l, b k l ∈ Ring.jacobson R :=
      fun k l ↦ (Ring.jacobson R).neg_mem (hA (Sum.inl k) (Sum.inr l))
    have hcub : (c * U₁₁_inv * b) i j ∈ Ring.jacobson R := by
      simpa using Matrix.mul_mul_apply_mem (I := Ring.jacobson R) hb (c * U₁₁_inv) 1 i j
    exact (Ring.jacobson R).add_mem (hA (Sum.inr i) (Sum.inr j)) hcub
  obtain ⟨v, hv⟩ := ih S hS_mem
  let L : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) R :=
    fromBlocks 1 0 (c * U₁₁_inv) 1
  let D : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) R :=
    fromBlocks U₁₁ 0 0 (1 - S)
  let U : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) R :=
    fromBlocks 1 (U₁₁_inv * b) 0 1
  have hL : IsUnit L :=
    ⟨⟨L, fromBlocks 1 0 (-(c * U₁₁_inv)) 1,
      by simp [L, fromBlocks_multiply], by simp [L, fromBlocks_multiply]⟩, rfl⟩
  have hD : IsUnit D :=
    ⟨⟨D, fromBlocks U₁₁_inv 0 0 (↑v⁻¹ : Matrix (Fin n) (Fin n) R),
      by simp [D, fromBlocks_multiply, hU₁₁_mul, ← hv],
      by simp [D, fromBlocks_multiply, hU₁₁_inv_mul, ← hv]⟩, rfl⟩
  have hU : IsUnit U :=
    ⟨⟨U, fromBlocks 1 (-(U₁₁_inv * b)) 0 1,
      by simp [U, fromBlocks_multiply], by simp [U, fromBlocks_multiply]⟩, rfl⟩
  have hfac : L * D * U = 1 - A := by
    have hLDU : L * D * U = fromBlocks U₁₁ b c (1 - A') := by
      simp only [L, D, U, fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add]
      rw [Matrix.mul_assoc c U₁₁_inv U₁₁, hU₁₁_inv_mul, Matrix.mul_one,
        ← Matrix.mul_assoc U₁₁ U₁₁_inv b, hU₁₁_mul, Matrix.one_mul,
        ← Matrix.mul_assoc c U₁₁_inv b]
      refine congrArg (fromBlocks U₁₁ b c) ?_
      dsimp [S]
      abel
    rw [hLDU]
    ext (i | i) (j | j)
    · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [U₁₁, hu]
    · simp [b, toBlocks₁₂]
    · simp [c, toBlocks₂₁]
    · simp [A', toBlocks₂₂, Matrix.one_apply]
  exact hfac ▸ (hL.mul hD).mul hU

/-- Induction on `n : ℕ` for invertibility of `1 - A` on `Fin n`. -/
private theorem isUnit_one_sub_fin_of_mem_jacobson :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) R),
      (∀ i j, A i j ∈ Ring.jacobson R) → IsUnit (1 - A)
  | 0, A, _ => by
    refine ⟨⟨1 - A, 1, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, rfl⟩
  | n + 1, A, hA => by
    let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
      finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
    let B : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) R := reindexRingEquiv R e.symm A
    have hB : ∀ i j, B i j ∈ Ring.jacobson R := fun i j ↦ hA (e i) (e j)
    have hUnitB : IsUnit (1 - B) :=
      isUnit_one_sub_fin_one_sum_of_mem_jacobson (isUnit_one_sub_fin_of_mem_jacobson n) B hB
    have hmap : reindexRingEquiv R e (1 - B) = 1 - A := by
      rw [map_sub, map_one]
      simp [B]
    exact hmap ▸ hUnitB.map (reindexRingEquiv R e)

variable {ι : Type*} [Fintype ι]

/-- Over an arbitrary ring `R` and finite index type `ι`, if every entry of `A : Matrix ι ι R`
belongs to the Jacobson radical `Ring.jacobson R`, then `1 - A` is a two-sided unit in
`Matrix ι ι R`. -/
theorem isUnit_one_sub_of_mem_jacobson [DecidableEq ι] {A : Matrix ι ι R}
    (hA : ∀ i j : ι, A i j ∈ Ring.jacobson R) : IsUnit (1 - A) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let B : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) R := reindexRingEquiv R e A
  have hB : ∀ i j, B i j ∈ Ring.jacobson R := fun i j ↦ hA (e.symm i) (e.symm j)
  have hUnitB : IsUnit (1 - B) := isUnit_one_sub_fin_of_mem_jacobson (Fintype.card ι) B hB
  have hmap : reindexRingEquiv R e.symm (1 - B) = 1 - A := by
    rw [map_sub, map_one]
    simp [B]
  exact hmap ▸ hUnitB.map (reindexRingEquiv R e.symm)

/-- Over an arbitrary ring `R` and finite index type `ι`, if every entry of `A : Matrix ι ι R`
belongs to `Ring.jacobson R`, then `1 + A` is a two-sided unit in `Matrix ι ι R`. -/
theorem isUnit_one_add_of_mem_jacobson [DecidableEq ι] {A : Matrix ι ι R}
    (hA : ∀ i j : ι, A i j ∈ Ring.jacobson R) : IsUnit (1 + A) := by
  rw [← sub_neg_eq_add]
  exact isUnit_one_sub_of_mem_jacobson fun i j ↦ (Ring.jacobson R).neg_mem (hA i j)

/-- Over an arbitrary ring `R` and finite index type `ι`, if every entry of `1 - A` belongs to
`Ring.jacobson R`, then `A` is a two-sided unit in `Matrix ι ι R`. -/
theorem isUnit_of_one_sub_mem_jacobson [DecidableEq ι] {A : Matrix ι ι R}
    (hA : ∀ i j : ι, (1 - A) i j ∈ Ring.jacobson R) : IsUnit A :=
  sub_sub_cancel 1 A ▸ isUnit_one_sub_of_mem_jacobson hA

/-- Over an arbitrary ring `R` and finite index type `ι`, if `1 - A i i ∈ Ring.jacobson R` for all
`i : ι` and `A i j ∈ Ring.jacobson R` for all `i ≠ j`, then `A` is a two-sided unit in
`Matrix ι ι R`. -/
theorem isUnit_of_one_sub_diag_mem_jacobson [DecidableEq ι] {A : Matrix ι ι R}
    (hdiag : ∀ i : ι, 1 - A i i ∈ Ring.jacobson R)
    (hoff : ∀ i j : ι, i ≠ j → A i j ∈ Ring.jacobson R) : IsUnit A := by
  refine isUnit_of_one_sub_mem_jacobson fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    simpa using hdiag i
  · simpa [Matrix.one_apply_ne hij] using (Ring.jacobson R).neg_mem (hoff i j hij)

/-- Over a (not necessarily commutative) local ring `R` and finite index type `ι`, if
`¬ IsUnit (1 - A i i)` for all `i : ι` and `¬ IsUnit (A i j)` for all `i ≠ j`, then `A` is a
two-sided unit in `Matrix ι ι R`. -/
theorem isUnit_of_not_isUnit_one_sub_diag [IsLocalRing R] [DecidableEq ι] {A : Matrix ι ι R}
    (hdiag : ∀ i : ι, ¬ IsUnit (1 - A i i))
    (hoff : ∀ i j : ι, i ≠ j → ¬ IsUnit (A i j)) : IsUnit A :=
  isUnit_of_one_sub_diag_mem_jacobson
    (fun i ↦ TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr (hdiag i))
    (fun i j hij ↦ TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr (hoff i j hij))

/-- If `A : Matrix ι ι R` has entries in `Ring.jacobson R` and a row vector `r : ι → R` satisfies
`r ᵥ* A = r`, then `r = 0`. -/
theorem eq_zero_of_vecMul_eq_of_mem_jacobson {A : Matrix ι ι R}
    (hA : ∀ i j : ι, A i j ∈ Ring.jacobson R) {r : ι → R} (hr : r ᵥ* A = r) : r = 0 := by
  classical
  obtain ⟨v, hv⟩ := (isUnit_one_sub_of_mem_jacobson hA).exists_right_inv
  have hzero : r ᵥ* (1 - A) = 0 := by
    rw [vecMul_sub, vecMul_one, hr, sub_self]
  rw [← vecMul_one r, ← hv, ← vecMul_vecMul, hzero, zero_vecMul]

/-- For `A : Matrix ι ι R` with entries in `Ring.jacobson R`, `r ᵥ* A = r` if and only if
`r = 0`. -/
theorem vecMul_eq_self_iff_eq_zero_of_mem_jacobson {A : Matrix ι ι R}
    (hA : ∀ i j : ι, A i j ∈ Ring.jacobson R) {r : ι → R} :
    r ᵥ* A = r ↔ r = 0 :=
  ⟨eq_zero_of_vecMul_eq_of_mem_jacobson hA, fun hr ↦ by rw [hr, zero_vecMul]⟩

/-- Pointwise form of `Matrix.eq_zero_of_vecMul_eq_of_mem_jacobson`: if `A : Matrix ι ι R` has
entries in `Ring.jacobson R` and `∑ i, r i * A i j = r j` for all `j`, then `r = 0`. -/
theorem eq_zero_of_vecMul_eq_self_of_mem_jacobson {A : Matrix ι ι R}
    (hA : ∀ i j : ι, A i j ∈ Ring.jacobson R) {r : ι → R}
    (hr : ∀ j : ι, ∑ i : ι, r i * A i j = r j) : r = 0 :=
  eq_zero_of_vecMul_eq_of_mem_jacobson hA (funext hr)

/-- If `A : Matrix ι ι R` has entries in `Ring.jacobson R` and a column vector `c : ι → R`
satisfies `A *ᵥ c = c`, then `c = 0`. -/
theorem eq_zero_of_mulVec_eq_of_mem_jacobson {A : Matrix ι ι R}
    (hA : ∀ i j : ι, A i j ∈ Ring.jacobson R) {c : ι → R} (hc : A *ᵥ c = c) : c = 0 := by
  classical
  obtain ⟨v, hv⟩ := (isUnit_one_sub_of_mem_jacobson hA).exists_left_inv
  have hzero : (1 - A) *ᵥ c = 0 := by
    rw [sub_mulVec, one_mulVec, hc, sub_self]
  rw [← one_mulVec c, ← hv, ← mulVec_mulVec, hzero, mulVec_zero]

/-- For `A : Matrix ι ι R` with entries in `Ring.jacobson R`, `A *ᵥ c = c` if and only if
`c = 0`. -/
theorem mulVec_eq_self_iff_eq_zero_of_mem_jacobson {A : Matrix ι ι R}
    (hA : ∀ i j : ι, A i j ∈ Ring.jacobson R) {c : ι → R} :
    A *ᵥ c = c ↔ c = 0 :=
  ⟨eq_zero_of_mulVec_eq_of_mem_jacobson hA, fun hc ↦ by rw [hc, mulVec_zero]⟩

/-- Pointwise form of `Matrix.eq_zero_of_mulVec_eq_of_mem_jacobson`: if `A : Matrix ι ι R` has
entries in `Ring.jacobson R` and `∑ j, A i j * c j = c i` for all `i`, then `c = 0`. -/
theorem eq_zero_of_mulVec_eq_self_of_mem_jacobson {A : Matrix ι ι R}
    (hA : ∀ i j : ι, A i j ∈ Ring.jacobson R) {c : ι → R}
    (hc : ∀ i : ι, ∑ j : ι, A i j * c j = c i) : c = 0 :=
  eq_zero_of_mulVec_eq_of_mem_jacobson hA (funext hc)

end Matrix

end JacobsonMatrix

/-!
### 2. Projective Nakayama Lemma without Finite Generation
-/

namespace Module.Projective

section Ring

variable {R : Type*} [Ring R] {P : Type*} [AddCommGroup P] [Module R P]

/-- **Projective Nakayama Lemma (without finite generation)**: if `P` is a projective left
`R`-module and `I ≤ Ring.jacobson R` is a left ideal closed under right multiplication by `R`
such that `I • ⊤ = ⊤`, then `P` is a subsingleton. -/
theorem subsingleton_of_smul_top_eq_top [Module.Projective R P] {I : Ideal R}
    (hI : I ≤ Ring.jacobson R) (hI_right : ∀ a ∈ I, ∀ r : R, a * r ∈ I)
    (hIP : I • (⊤ : Submodule R P) = ⊤) : Subsingleton P := by
  classical
  obtain ⟨Φ, hΦ⟩ := Module.Projective.out (R := R) (P := P)
  have hΦI : ∀ u v : P, Φ u v ∈ I := fun u v ↦ by
    have hu : u ∈ I • (⊤ : Submodule R P) := by
      rw [hIP]
      exact Submodule.mem_top
    refine Submodule.smul_induction_on hu (fun a ha p _ ↦ ?_) (fun x y hx hy ↦ ?_)
    · rw [map_smul, smul_apply, smul_eq_mul]
      exact hI_right a ha (Φ p v)
    · rw [map_add, add_apply]
      exact I.add_mem hx hy
  refine subsingleton_iff_forall_eq 0 |>.mpr fun x ↦ ?_
  let S : Finset P := (Φ x).support
  have hsum : ∑ u ∈ S, Φ x u • u = x := by
    simpa [S, Finsupp.linearCombination_apply, Finsupp.sum] using hΦ x
  have hΦ_eq : ∀ v ∈ S, ∑ u ∈ S, Φ x u * Φ u v = Φ x v := fun v _ ↦ by
    have h1 := congrArg ((FunLike.evalLinearMap R (P →₀ R) v).comp Φ) hsum
    simpa [map_sum, smul_eq_mul] using h1
  let A : Matrix S S R := Matrix.of fun u v ↦ Φ u.val v.val
  let r : S → R := fun u ↦ Φ x u.val
  have hA : ∀ u v : S, A u v ∈ Ring.jacobson R := fun u v ↦ hI (hΦI u.val v.val)
  have hr : ∀ v : S, ∑ u : S, r u * A u v = r v := fun v ↦ by
    change ∑ u ∈ S.attach, Φ x u.val * Φ u.val v.val = Φ x v.val
    rw [Finset.sum_attach S (fun u ↦ Φ x u * Φ u v.val)]
    exact hΦ_eq v.val v.property
  have hr0 : r = 0 := Matrix.eq_zero_of_vecMul_eq_self_of_mem_jacobson hA hr
  have hΦx0 : Φ x = 0 := by
    ext u
    by_cases hu : u ∈ S
    · exact congrFun hr0 ⟨u, hu⟩
    · exact Finsupp.notMem_support_iff.mp hu
  calc
    x = Finsupp.linearCombination R id (Φ x) := (hΦ x).symm
    _ = 0 := by rw [hΦx0, map_zero]

/-- **Relative Projective Nakayama Lemma**: if `N` is a submodule of `P` such that `P ⧸ N` is
projective, `I ≤ Ring.jacobson R` is closed under right multiplication by `R`, and
`N ⊔ I • ⊤ = ⊤`, then `N = ⊤`. -/
theorem eq_top_of_sup_smul_top_eq_top {N : Submodule R P} [Module.Projective R (P ⧸ N)]
    {I : Ideal R} (hI : I ≤ Ring.jacobson R) (hI_right : ∀ a ∈ I, ∀ r : R, a * r ∈ I)
    (hN : N ⊔ I • (⊤ : Submodule R P) = ⊤) : N = ⊤ := by
  have hquot : I • (⊤ : Submodule R (P ⧸ N)) = ⊤ := by
    have hmap := congrArg (Submodule.map N.mkQ) hN
    rw [Submodule.map_sup, N.mkQ_map_self, bot_sup_eq, Submodule.map_smul'',
      Submodule.map_top, N.range_mkQ] at hmap
    exact hmap
  have : Subsingleton (P ⧸ N) := subsingleton_of_smul_top_eq_top hI hI_right hquot
  exact Submodule.Quotient.subsingleton_iff.mp this

/-- **Complemented Submodule Projective Nakayama Lemma**: if `P` is projective, `N` is a
complemented submodule of `P` (`∃ N', IsCompl N N'`), `I ≤ Ring.jacobson R` is closed under right
multiplication by `R`, and `N ⊔ I • ⊤ = ⊤`, then `N = ⊤`. -/
theorem eq_top_of_isCompl_of_sup_smul_top_eq_top [Module.Projective R P] {N : Submodule R P}
    (hcompl : ∃ N' : Submodule R P, IsCompl N N') {I : Ideal R} (hI : I ≤ Ring.jacobson R)
    (hI_right : ∀ a ∈ I, ∀ r : R, a * r ∈ I) (hN : N ⊔ I • (⊤ : Submodule R P) = ⊤) :
    N = ⊤ := by
  obtain ⟨N', hNN'⟩ := hcompl
  have : Module.Projective R N' := Module.Projective.of_isCompl hNN'.symm
  have : Module.Projective R (P ⧸ N) :=
    Module.Projective.of_equiv (Submodule.quotientEquivOfIsCompl N N' hNN').symm
  exact eq_top_of_sup_smul_top_eq_top hI hI_right hN

/-- For any projective left `R`-module `P`, `Ring.jacobson R • ⊤ = ⊤` if and only if `P` is a
subsingleton. -/
@[simp]
theorem jacobson_smul_top_eq_top_iff [Module.Projective R P] :
    Ring.jacobson R • (⊤ : Submodule R P) = ⊤ ↔ Subsingleton P := by
  refine ⟨subsingleton_of_smul_top_eq_top le_rfl
    (fun _ ha r ↦ (Ring.jacobson R).mul_mem_right r ha), fun _ ↦ Subsingleton.elim _ _⟩

/-- For any nontrivial projective left `R`-module `P`, `Ring.jacobson R • ⊤ < ⊤`. -/
theorem jacobson_smul_top_lt_top [Module.Projective R P] [Nontrivial P] :
    Ring.jacobson R • (⊤ : Submodule R P) < ⊤ :=
  lt_top_iff_ne_top.mpr (mt jacobson_smul_top_eq_top_iff.mp (not_subsingleton P))

/-- If `N` is a submodule of `P` with `P ⧸ N` projective and `N ⊔ Ring.jacobson R • ⊤ = ⊤`, then
`N = ⊤`. -/
theorem eq_top_of_sup_jacobson_smul_top_eq_top {N : Submodule R P} [Module.Projective R (P ⧸ N)]
    (hN : N ⊔ Ring.jacobson R • (⊤ : Submodule R P) = ⊤) : N = ⊤ :=
  eq_top_of_sup_smul_top_eq_top le_rfl (fun _ ha r ↦ (Ring.jacobson R).mul_mem_right r ha) hN

/-- If `P` is projective and `N` is a complemented submodule of `P` satisfying
`N ⊔ Ring.jacobson R • ⊤ = ⊤`, then `N = ⊤`. -/
theorem eq_top_of_isCompl_of_sup_jacobson_smul_top_eq_top [Module.Projective R P]
    {N : Submodule R P} (hcompl : ∃ N' : Submodule R P, IsCompl N N')
    (hN : N ⊔ Ring.jacobson R • (⊤ : Submodule R P) = ⊤) : N = ⊤ :=
  eq_top_of_isCompl_of_sup_smul_top_eq_top hcompl le_rfl
    (fun _ ha r ↦ (Ring.jacobson R).mul_mem_right r ha) hN

end Ring

section CommLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R] {P : Type*} [AddCommGroup P] [Module R P]
  [Module.Projective R P]

/-- Over a commutative local ring `R`, `IsLocalRing.maximalIdeal R • ⊤ = ⊤` on a projective
`R`-module `P` if and only if `P` is a subsingleton. -/
@[simp]
theorem maximalIdeal_smul_top_eq_top_iff :
    IsLocalRing.maximalIdeal R • (⊤ : Submodule R P) = ⊤ ↔ Subsingleton P := by
  rw [← IsLocalRing.ringJacobson_eq_maximalIdeal R, jacobson_smul_top_eq_top_iff]

/-- Over a commutative local ring `R`, any nontrivial projective `R`-module `P` satisfies
`IsLocalRing.maximalIdeal R • ⊤ < ⊤`. -/
theorem maximalIdeal_smul_top_lt_top [Nontrivial P] :
    IsLocalRing.maximalIdeal R • (⊤ : Submodule R P) < ⊤ := by
  rw [← IsLocalRing.ringJacobson_eq_maximalIdeal R]
  exact jacobson_smul_top_lt_top

end CommLocalRing

/-!
### 3. Sharpness on Flat Non-Projective Modules: $\mathbb{Q}$ over $\mathbb{Z}_{(2)}$
-/

/-- Local primality instance for the principal ideal `(2)` in `ℤ`. -/
local instance instIsPrimeSpanTwoInt : (Ideal.span {(2 : ℤ)}).IsPrime :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  (Int.ideal_span_isMaximal_of_prime 2).isPrime

section FlatCounterexample

/-- Local `Localization.AtPrime p`-algebra structure on `ℚ` for any prime ideal `p` of `ℤ`. -/
noncomputable local instance instAlgebraLocalizationAtPrimeIntRat (p : Ideal ℤ) [p.IsPrime] :
    Algebra (Localization.AtPrime p) ℚ :=
  IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.AtPrime p) ℚ
    p.primeCompl (nonZeroDivisors ℤ) p.primeCompl_le_nonZeroDivisors

/-- Over the local ring `ℤ_{(2)}`, `ℚ` is a flat module. -/
theorem flat_rat_localization_atPrime_span_two_int :
    Module.Flat (Localization.AtPrime (Ideal.span {(2 : ℤ)})) ℚ := by
  let p2 : Ideal ℤ := Ideal.span {(2 : ℤ)}
  let R₂ := Localization.AtPrime p2
  have : @IsScalarTower ℤ R₂ ℚ Algebra.toSMul Algebra.toSMul ZSMul.toSMul :=
    @IsScalarTower.mk ℤ R₂ ℚ Algebra.toSMul Algebra.toSMul ZSMul.toSMul fun n r q ↦ by
      simp [Algebra.smul_def, mul_assoc]
  exact (Module.flat_iff_of_isLocalization R₂ p2.primeCompl ℚ).mpr
    (IsLocalization.flat ℚ (nonZeroDivisors ℤ))

/-- Over the local ring `R₂ = ℤ_{(2)}`, the Jacobson radical satisfies `J(R₂) • ℚ = ℚ`
(`Ring.jacobson R₂ • ⊤ = ⊤`), even though `ℚ` is nontrivial. -/
theorem jacobson_smul_top_rat_localization_atPrime_span_two_int :
    Ring.jacobson (Localization.AtPrime (Ideal.span {(2 : ℤ)})) •
      (⊤ : Submodule (Localization.AtPrime (Ideal.span {(2 : ℤ)})) ℚ) = ⊤ := by
  let p2 : Ideal ℤ := Ideal.span {(2 : ℤ)}
  let R₂ := Localization.AtPrime p2
  rw [eq_top_iff]
  intro q _
  have h2m : algebraMap ℤ R₂ 2 ∈ IsLocalRing.maximalIdeal R₂ :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff R₂ p2 2).mpr (Ideal.mem_span_singleton_self 2)
  have h2j : algebraMap ℤ R₂ 2 ∈ Ring.jacobson R₂ := by
    rwa [IsLocalRing.ringJacobson_eq_maximalIdeal R₂]
  have hq : (algebraMap ℤ R₂ 2) • (q / 2) = q := by
    rw [Algebra.smul_def, map_ofNat, map_ofNat, mul_div_cancel₀ _ (two_ne_zero' ℚ)]
  exact hq ▸ Submodule.smul_mem_smul h2j Submodule.mem_top

/-- Over the local ring `R₂ = ℤ_{(2)}`, the maximal ideal satisfies `𝔪 • ℚ = ℚ`
(`IsLocalRing.maximalIdeal R₂ • ⊤ = ⊤`). -/
theorem maximalIdeal_smul_top_rat_localization_atPrime_span_two_int :
    IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)})) •
      (⊤ : Submodule (Localization.AtPrime (Ideal.span {(2 : ℤ)})) ℚ) = ⊤ := by
  rw [← IsLocalRing.ringJacobson_eq_maximalIdeal,
    jacobson_smul_top_rat_localization_atPrime_span_two_int]

/-- Over the local ring `ℤ_{(2)}`, `ℚ` is not a projective module. -/
theorem not_projective_rat_localization_atPrime_span_two_int :
    ¬ Module.Projective (Localization.AtPrime (Ideal.span {(2 : ℤ)})) ℚ := fun hproj ↦ by
  have hlt :=
    @jacobson_smul_top_lt_top (Localization.AtPrime (Ideal.span {(2 : ℤ)})) _ ℚ _ _ hproj _
  exact hlt.ne jacobson_smul_top_rat_localization_atPrime_span_two_int

/-- Bundled sharpness witness for the projective Nakayama lemma: over the local ring
`R₂ = ℤ_{(2)}`, `ℚ` is nontrivial and flat yet satisfies `Ring.jacobson R₂ • ⊤ = ⊤` and is not
projective over `R₂`. -/
theorem flat_and_jacobson_smul_top_eq_top_and_not_projective_rat :
    IsLocalRing (Localization.AtPrime (Ideal.span {(2 : ℤ)})) ∧
      Nontrivial ℚ ∧
      Module.Flat (Localization.AtPrime (Ideal.span {(2 : ℤ)})) ℚ ∧
      Ring.jacobson (Localization.AtPrime (Ideal.span {(2 : ℤ)})) •
        (⊤ : Submodule (Localization.AtPrime (Ideal.span {(2 : ℤ)})) ℚ) = ⊤ ∧
      ¬ Module.Projective (Localization.AtPrime (Ideal.span {(2 : ℤ)})) ℚ :=
  ⟨inferInstance, inferInstance, flat_rat_localization_atPrime_span_two_int,
    jacobson_smul_top_rat_localization_atPrime_span_two_int,
    not_projective_rat_localization_atPrime_span_two_int⟩

end FlatCounterexample

/-!
### 4. Unimodular Elements and Rank-One Splitting
-/

section Unimodular

variable {R : Type*} [Ring R] {P : Type*} [AddCommGroup P] [Module R P]

/-- Over a nontrivial ring `R`, any unimodular element `x : P` lies outside
`Ring.jacobson R • ⊤`. -/
theorem notMem_jacobson_smul_top_of_isUnimodular [Nontrivial R] {x : P}
    (hx : Module.IsUnimodular R x) :
    x ∉ Ring.jacobson R • (⊤ : Submodule R P) := by
  obtain ⟨φ, hφ⟩ := Module.isUnimodular_iff.mp hx
  intro hmem
  have hφ_mem : ∀ y ∈ Ring.jacobson R • (⊤ : Submodule R P), φ y ∈ Ring.jacobson R := fun y hy ↦
    Submodule.smul_induction_on hy
      (fun r hr p _ ↦ by
        rw [map_smul, smul_eq_mul]
        exact (Ring.jacobson R).mul_mem_right (φ p) hr)
      (fun u v hu hv ↦ by
        rw [map_add]
        exact (Ring.jacobson R).add_mem hu hv)
  have h1 : (1 : R) ∈ Ring.jacobson R := hφ ▸ hφ_mem x hmem
  exact (Ring.jacobson_lt_top R).ne ((Ring.jacobson R).eq_top_iff_one.mpr h1)

/-- Whenever a linear functional `φ : P →ₗ[R] R` satisfies `φ x = 1`, scalar multiplication
`r ↦ r • x` defines an explicit `R`-linear equivalence `R ≃ₗ[R] Submodule.span R {x}` with inverse
`y ↦ φ y`. -/
def spanSingletonEquivOfApplyEqOne {x : P} {φ : P →ₗ[R] R} (hφ : φ x = 1) :
    R ≃ₗ[R] Submodule.span R {x} where
  toFun r := ⟨r • x, Submodule.mem_span_singleton.mpr ⟨r, rfl⟩⟩
  map_add' r s := by ext; exact add_smul r s x
  map_smul' r s := by ext; exact mul_smul r s x
  invFun y := φ y.val
  left_inv r := by simp [hφ]
  right_inv y := by
    ext
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp y.property
    simp [← hr, hφ]

/-- Definitional characterization of `spanSingletonEquivOfApplyEqOne` on scalars. -/
theorem spanSingletonEquivOfApplyEqOne_def {x : P} {φ : P →ₗ[R] R} (hφ : φ x = 1) (r : R) :
    spanSingletonEquivOfApplyEqOne hφ r = ⟨r • x, Submodule.mem_span_singleton.mpr ⟨r, rfl⟩⟩ := by
  rfl

/-- Coercing `spanSingletonEquivOfApplyEqOne hφ r` to `P` gives `r • x`. -/
@[simp]
theorem coe_spanSingletonEquivOfApplyEqOne_apply {x : P} {φ : P →ₗ[R] R} (hφ : φ x = 1) (r : R) :
    (spanSingletonEquivOfApplyEqOne hφ r : P) = r • x := by
  rfl

/-- Applying the inverse of `spanSingletonEquivOfApplyEqOne hφ` to `y ∈ R ∙ x` evaluates `φ y`. -/
@[simp]
theorem spanSingletonEquivOfApplyEqOne_symm_apply {x : P} {φ : P →ₗ[R] R} (hφ : φ x = 1)
    (y : Submodule.span R {x}) :
    (spanSingletonEquivOfApplyEqOne hφ).symm y = φ y.val := by
  rfl

/-- Whenever `φ : P →ₗ[R] R` satisfies `φ x = 1`, the cyclic submodule `Submodule.span R {x}` is
free over `R`. -/
theorem free_span_singleton_of_apply_eq_one {x : P} {φ : P →ₗ[R] R} (hφ : φ x = 1) :
    Module.Free R (Submodule.span R {x}) :=
  Module.Free.of_equiv (spanSingletonEquivOfApplyEqOne hφ)

/-- Whenever `φ : P →ₗ[R] R` satisfies `φ x = 1`, the cyclic submodule `Submodule.span R {x}` and
`LinearMap.ker φ` are complementary submodules of `P` (`P = (R ∙ x) ⊕ ker φ`). -/
theorem isCompl_span_singleton_ker_of_apply_eq_one {x : P} {φ : P →ₗ[R] R} (hφ : φ x = 1) :
    IsCompl (Submodule.span R {x}) (LinearMap.ker φ) := by
  let e := spanSingletonEquivOfApplyEqOne hφ
  let f : P →ₗ[R] Submodule.span R {x} := e.toLinearMap ∘ₗ φ
  have hker : LinearMap.ker f = LinearMap.ker φ := by
    ext p
    simp [f]
  exact hker ▸ LinearMap.isCompl_of_proj fun y ↦ e.apply_symm_apply y

/-- For any unimodular element `x : P`, the cyclic submodule `Submodule.span R {x}` is free and
admits a direct-sum complement in `P`. -/
theorem free_and_exists_isCompl_of_isUnimodular {x : P} (hx : Module.IsUnimodular R x) :
    Module.Free R (Submodule.span R {x}) ∧
      ∃ K : Submodule R P, IsCompl (Submodule.span R {x}) K := by
  obtain ⟨φ, hφ⟩ := Module.isUnimodular_iff.mp hx
  exact ⟨free_span_singleton_of_apply_eq_one hφ,
    LinearMap.ker φ, isCompl_span_singleton_ker_of_apply_eq_one hφ⟩

end Unimodular

section UnimodularCommLocal

/-- Positive unimodular witness over the local ring `R₂ = ℤ_{(2)}`: `(1, 2) ∈ R₂ × R₂` is
unimodular. -/
theorem isUnimodular_one_two_localization_atPrime_span_two_int :
    Module.IsUnimodular (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
      ((1, 2) : Localization.AtPrime (Ideal.span {(2 : ℤ)}) ×
        Localization.AtPrime (Ideal.span {(2 : ℤ)})) :=
  Module.isUnimodular_iff.mpr ⟨LinearMap.fst _ _ _, rfl⟩

/-- Negative unimodular witness over the local ring `R₂ = ℤ_{(2)}`: `(2, 2) ∈ R₂ × R₂` is not
unimodular because `(2, 2) ∈ 𝔪 • (R₂ × R₂)`. -/
theorem not_isUnimodular_two_two_localization_atPrime_span_two_int :
    ¬ Module.IsUnimodular (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
      ((2, 2) : Localization.AtPrime (Ideal.span {(2 : ℤ)}) ×
        Localization.AtPrime (Ideal.span {(2 : ℤ)})) := by
  let p2 : Ideal ℤ := Ideal.span {(2 : ℤ)}
  let R₂ := Localization.AtPrime p2
  rw [Module.isUnimodular_iff_notMem_maximalIdeal_smul_top, not_not]
  have h2m : algebraMap ℤ R₂ 2 ∈ IsLocalRing.maximalIdeal R₂ :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff R₂ p2 2).mpr (Ideal.mem_span_singleton_self 2)
  have heq : (algebraMap ℤ R₂ 2) • ((1, 1) : R₂ × R₂) = (2, 2) := by
    ext <;> simp
  exact heq ▸ Submodule.smul_mem_smul h2m Submodule.mem_top

end UnimodularCommLocal

end Module.Projective
