module

public import PaperLib.FieldTheory.GaloisGroups.SimpleResolvent.SoicherTheorem
public import TauCeti.RingTheory.Polynomial.Resultant.Basic

import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.FieldTheory.GaloisGroups.Quartic.Examples
import TauCeti.RingTheory.Polynomial.Monic.Irreducible

/-!
# Pair-Sum and Pair-Product Resolvents, Resultant Identities, and Quartic Sharpness

We define the pair-sum (`X 0 + X 1`) and pair-product (`X 0 * X 1`) multivariable invariants in
`MvPolynomial (Fin n) K` (`2 ≤ n`), compute their exact `2`-set stabilizers and `S_n`-equivariant
coset bijections to `{S : Finset (Fin n) // S.card = 2}`, prove the bivariate resultant square
identities for `f.galoisResolvent (pairSumInv K n hn)` (when `ringChar K ≠ 2`) and
`f.galoisResolvent (pairProdInv K n hn)` (over any field `K`), and establish the sharpness witness
`X ^ 4 + 1` over `ℚ`:

- `(X ^ 4 + 1).galoisResolvent (pairSumInv ℚ 4 _) = X ^ 2 * (X ^ 2 - 2) * (X ^ 2 + 2)` (not
  separable),
- it has `2` multiplicity-one monic separable irreducible factors (`X ^ 2 - 2` and `X ^ 2 + 2`),
- whereas the Galois group (`4T2 ≃ V₄`) has `3` orbits on the `6` cosets of the pair-sum
  stabilizer (showing that the orbit-to-factor bijection in Soicher's theorem fails when the
  resolvent has repeated roots).

## Main declarations

- `Polynomial.pairSumInv`, `Polynomial.pairSumInv_def`, `Polynomial.pairProdInv`,
  `Polynomial.pairProdInv_def`, `Polynomial.mem_renameStabilizer_pairSumInv_iff`,
  `Polynomial.mem_renameStabilizer_pairProdInv_iff`.
- `Polynomial.pairSumCosetEquiv`, `Polynomial.pairSumCosetEquiv_mk`,
  `Polynomial.pairSumCosetEquiv_smul`, `Polynomial.pairProdCosetEquiv`,
  `Polynomial.pairProdCosetEquiv_mk`, `Polynomial.pairProdCosetEquiv_smul`.
- `Polynomial.pairSum_galoisResolvent_sq_resultant`,
  `Polynomial.pairProd_galoisResolvent_sq_resultant`.
- `Polynomial.galoisResolvent_pairSumInv_X_pow_four_add_one`,
  `Polynomial.not_separable_galoisResolvent_pairSumInv_X_pow_four_add_one`,
  `Polynomial.natCard_galoisResolventSimpleFactor_pairSumInv_X_pow_four_add_one`,
  `Polynomial.natCard_orbitQuotient_pairSumInv_X_pow_four_add_one`.

## References

* Malcolm Hoong Wai Chen, *Elementary characterization of the Galois groups of $x^{12}+ax^6+b$*,
  arXiv:2410.00870 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise
open Equiv MulAction

namespace Polynomial

section PairResolvents

section Invariants

variable (K : Type*) [CommSemiring K]

/-- The pair-sum multivariable invariant `X 0 + X 1` in `MvPolynomial (Fin n) K` (`2 ≤ n`). -/
@[expose] noncomputable def pairSumInv (n : ℕ) (hn : 2 ≤ n) : MvPolynomial (Fin n) K :=
  MvPolynomial.X ⟨0, by omega⟩ + MvPolynomial.X ⟨1, by omega⟩

theorem pairSumInv_def (n : ℕ) (hn : 2 ≤ n) :
    pairSumInv K n hn = MvPolynomial.X ⟨0, by omega⟩ + MvPolynomial.X ⟨1, by omega⟩ := rfl

/-- The pair-product multivariable invariant `X 0 * X 1` in `MvPolynomial (Fin n) K` (`2 ≤ n`). -/
@[expose] noncomputable def pairProdInv (n : ℕ) (hn : 2 ≤ n) : MvPolynomial (Fin n) K :=
  MvPolynomial.X ⟨0, by omega⟩ * MvPolynomial.X ⟨1, by omega⟩

theorem pairProdInv_def (n : ℕ) (hn : 2 ≤ n) :
    pairProdInv K n hn = MvPolynomial.X ⟨0, by omega⟩ * MvPolynomial.X ⟨1, by omega⟩ := rfl

variable {K}

private lemma mem_pair_of_set_eq {n : ℕ} {i₀ i₁ a b : Fin n}
    (ha : a = i₀ ∨ a = i₁) (hb : b = i₀ ∨ b = i₁) (hne : a ≠ b) :
    (a = i₀ ∧ b = i₁) ∨ (a = i₁ ∧ b = i₀) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hne rfl).elim
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact (hne rfl).elim

/-- The stabilizer in `Equiv.Perm (Fin n)` of `pairSumInv K n hn` (over any nontrivial ring `K`)
consists precisely of the permutations preserving `{⟨0, _⟩, ⟨1, _⟩}`. -/
theorem mem_renameStabilizer_pairSumInv_iff [Nontrivial K] {n : ℕ} (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    σ ∈ MvPolynomial.renameStabilizer (pairSumInv K n hn) ↔
      ({σ ⟨0, by omega⟩, σ ⟨1, by omega⟩} : Finset (Fin n)) =
        {⟨0, by omega⟩, ⟨1, by omega⟩} := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  rw [MvPolynomial.mem_renameStabilizer, pairSumInv_def, map_add, MvPolynomial.rename_X,
    MvPolynomial.rename_X]
  constructor
  · intro h
    have hmem (j : Fin n) (hj : j = σ i₀ ∨ j = σ i₁) : j = i₀ ∨ j = i₁ := by
      have hev := congrArg (MvPolynomial.eval fun x : Fin n ↦ if x = j then (1 : K) else 0) h
      simp only [map_add, MvPolynomial.eval_X] at hev
      by_contra hnot; push Not at hnot
      have hne : σ i₀ ≠ σ i₁ := σ.injective.ne hi₀₁
      have hl : (if i₀ = j then (1 : K) else 0) + (if i₁ = j then 1 else 0) = 0 := by
        simp [hnot.1.symm, hnot.2.symm]
      rw [hl] at hev
      rcases hj with rfl | rfl
      · have hr : (if σ i₀ = σ i₀ then (1 : K) else 0) +
            (if σ i₁ = σ i₀ then 1 else 0) = 1 := by simp [hne.symm]
        exact one_ne_zero (hr.symm.trans hev)
      · have hr : (if σ i₀ = σ i₁ then (1 : K) else 0) +
            (if σ i₁ = σ i₁ then 1 else 0) = 1 := by simp [hne]
        exact one_ne_zero (hr.symm.trans hev)
    rcases mem_pair_of_set_eq (hmem _ (Or.inl rfl)) (hmem _ (Or.inr rfl))
        (σ.injective.ne hi₀₁) with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · simp [i₀, i₁, h0, h1]
    · simp [i₀, i₁, h0, h1, Finset.pair_comm]
  · intro h
    have hm (x : Fin n) (hx : x = σ ⟨0, by omega⟩ ∨ x = σ ⟨1, by omega⟩) :
        x = i₀ ∨ x = i₁ := by
      have hmem : x ∈ ({i₀, i₁} : Finset (Fin n)) := by rw [← h]; simp [hx]
      simpa using hmem
    rcases mem_pair_of_set_eq (hm _ (Or.inl rfl)) (hm _ (Or.inr rfl))
        (σ.injective.ne hi₀₁) with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · simp [i₀, i₁, h0, h1]
    · rw [show σ ⟨0, by omega⟩ = i₁ from h0, show σ ⟨1, by omega⟩ = i₀ from h1, add_comm]

/-- The stabilizer in `Equiv.Perm (Fin n)` of `pairProdInv K n hn` (over any nontrivial ring `K`)
consists precisely of the permutations preserving `{⟨0, _⟩, ⟨1, _⟩}`. -/
theorem mem_renameStabilizer_pairProdInv_iff [Nontrivial K] {n : ℕ} (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    σ ∈ MvPolynomial.renameStabilizer (pairProdInv K n hn) ↔
      ({σ ⟨0, by omega⟩, σ ⟨1, by omega⟩} : Finset (Fin n)) =
        {⟨0, by omega⟩, ⟨1, by omega⟩} := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  rw [MvPolynomial.mem_renameStabilizer, pairProdInv_def, map_mul, MvPolynomial.rename_X,
    MvPolynomial.rename_X]
  constructor
  · intro h
    have hmem (j : Fin n) (hj : j = i₀ ∨ j = i₁) : j = σ i₀ ∨ j = σ i₁ := by
      have hev := congrArg
        (MvPolynomial.eval fun x : Fin n ↦ if x = σ i₀ ∨ x = σ i₁ then (1 : K) else 0) h
      simp only [map_mul, MvPolynomial.eval_X] at hev
      have hl : ((if σ i₀ = σ i₀ ∨ σ i₀ = σ i₁ then (1 : K) else 0) *
          if σ i₁ = σ i₀ ∨ σ i₁ = σ i₁ then 1 else 0) = 1 := by simp
      rw [hl] at hev
      by_contra hnot
      rcases hj with rfl | rfl
      · have hr : ((if i₀ = σ i₀ ∨ i₀ = σ i₁ then (1 : K) else 0) *
            if i₁ = σ i₀ ∨ i₁ = σ i₁ then 1 else 0) = 0 := by simp [hnot]
        exact one_ne_zero (hev.trans hr)
      · have hr : ((if i₀ = σ i₀ ∨ i₀ = σ i₁ then (1 : K) else 0) *
            if i₁ = σ i₀ ∨ i₁ = σ i₁ then 1 else 0) = 0 := by simp [hnot]
        exact one_ne_zero (hev.trans hr)
    rcases mem_pair_of_set_eq (hmem _ (Or.inl rfl)) (hmem _ (Or.inr rfl)) hi₀₁ with
        ⟨h0, h1⟩ | ⟨h0, h1⟩
    · simp [i₀, i₁, ← h0, ← h1]
    · simp [i₀, i₁, ← h0, ← h1, Finset.pair_comm]
  · intro h
    have hm (x : Fin n) (hx : x = σ ⟨0, by omega⟩ ∨ x = σ ⟨1, by omega⟩) :
        x = i₀ ∨ x = i₁ := by
      have hmem : x ∈ ({i₀, i₁} : Finset (Fin n)) := by rw [← h]; simp [hx]
      simpa using hmem
    rcases mem_pair_of_set_eq (hm _ (Or.inl rfl)) (hm _ (Or.inr rfl))
        (σ.injective.ne hi₀₁) with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · simp [i₀, i₁, h0, h1]
    · rw [show σ ⟨0, by omega⟩ = i₁ from h0, show σ ⟨1, by omega⟩ = i₀ from h1, mul_comm]

private noncomputable def twoSetStabilizerCosetEquiv {n : ℕ} (hn : 2 ≤ n)
    (H : Subgroup (Equiv.Perm (Fin n)))
    (hH : ∀ σ : Equiv.Perm (Fin n),
      σ ∈ H ↔ ({σ ⟨0, by omega⟩, σ ⟨1, by omega⟩} : Finset (Fin n)) =
        {⟨0, by omega⟩, ⟨1, by omega⟩}) :
    Equiv.Perm (Fin n) ⧸ H ≃ {S : Finset (Fin n) // S.card = 2} :=
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have himage (σ : Equiv.Perm (Fin n)) :
      ({σ i₀, σ i₁} : Finset (Fin n)) = σ • ({i₀, i₁} : Finset (Fin n)) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_smul_finset, Equiv.Perm.smul_def]
    exact ⟨by rintro (rfl | rfl); exacts [⟨i₀, Or.inl rfl, rfl⟩, ⟨i₁, Or.inr rfl, rfl⟩],
      by rintro ⟨a, (rfl | rfl), rfl⟩; exacts [Or.inl rfl, Or.inr rfl]⟩
  have hcard (σ : Equiv.Perm (Fin n)) : ({σ i₀, σ i₁} : Finset (Fin n)).card = 2 :=
    Finset.card_pair (σ.injective.ne hi₀₁)
  Equiv.ofBijective
    (Quotient.lift (fun σ : Equiv.Perm (Fin n) ↦ ⟨{σ i₀, σ i₁}, hcard σ⟩)
      fun a b hab ↦ Subtype.ext <| by
        have hba : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
        rw [hH] at hba
        calc ({a i₀, a i₁} : Finset (Fin n)) = a • ({i₀, i₁} : Finset (Fin n)) := himage a
          _ = a • ((a⁻¹ * b) • ({i₀, i₁} : Finset (Fin n))) := by rw [← himage (a⁻¹ * b), hba]
          _ = b • ({i₀, i₁} : Finset (Fin n)) := by rw [← mul_smul, mul_inv_cancel_left]
          _ = ({b i₀, b i₁} : Finset (Fin n)) := (himage b).symm)
    ⟨fun p q ↦ Quotient.inductionOn₂ p q fun a b hab ↦ by
      apply Quotient.sound
      change QuotientGroup.leftRel H a b
      rw [QuotientGroup.leftRel_apply, hH]
      have hab' : a • ({i₀, i₁} : Finset (Fin n)) = b • ({i₀, i₁} : Finset (Fin n)) := by
        rw [← himage a, ← himage b]; exact congrArg Subtype.val hab
      rw [himage (a⁻¹ * b), mul_smul, ← hab', inv_smul_smul],
     fun ⟨S, hS⟩ ↦ by
      classical
      let P : Finset (Fin n) := {i₀, i₁}
      have hPcard : P.card = 2 := Finset.card_pair hi₀₁
      let e₁ := Fintype.equivOfCardEq (show Fintype.card P = Fintype.card S by
        simp only [Fintype.card_coe, hPcard, hS])
      let e₂ := Fintype.equivOfCardEq (show Fintype.card (Pᶜ : Finset (Fin n)) =
        Fintype.card (Sᶜ : Finset (Fin n)) by
          simp only [Fintype.card_coe, Finset.card_compl, hPcard, hS])
      let σ : Equiv.Perm (Fin n) :=
        { toFun := fun x ↦ if hx : x ∈ P then (e₁ ⟨x, hx⟩).val
            else (e₂ ⟨x, Finset.mem_compl.mpr hx⟩).val
          invFun := fun y ↦ if hy : y ∈ S then (e₁.symm ⟨y, hy⟩).val
            else (e₂.symm ⟨y, Finset.mem_compl.mpr hy⟩).val
          left_inv := fun x ↦ by
            by_cases hx : x ∈ P
            · simp [hx, (e₁ ⟨x, hx⟩).property]
            · simp [hx, Finset.mem_compl.mp (e₂ ⟨x, Finset.mem_compl.mpr hx⟩).property]
          right_inv := fun y ↦ by
            by_cases hy : y ∈ S
            · simp [hy, (e₁.symm ⟨y, hy⟩).property]
            · simp [hy, Finset.mem_compl.mp (e₂.symm ⟨y, Finset.mem_compl.mpr hy⟩).property] }
      refine ⟨QuotientGroup.mk σ, Subtype.ext ?_⟩
      change ({σ i₀, σ i₁} : Finset (Fin n)) = S
      refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) (by rw [hS, hcard σ])
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · have hi : i₀ ∈ P := by simp [P]
        simp [σ, hi, (e₁ ⟨i₀, hi⟩).property]
      · have hi : i₁ ∈ P := by simp [P]
        simp [σ, hi, (e₁ ⟨i₁, hi⟩).property]⟩

private theorem twoSetStabilizerCosetEquiv_mk {n : ℕ} (hn : 2 ≤ n)
    (H : Subgroup (Equiv.Perm (Fin n)))
    (hH : ∀ σ : Equiv.Perm (Fin n),
      σ ∈ H ↔ ({σ ⟨0, by omega⟩, σ ⟨1, by omega⟩} : Finset (Fin n)) =
        {⟨0, by omega⟩, ⟨1, by omega⟩})
    (σ : Equiv.Perm (Fin n)) :
    (twoSetStabilizerCosetEquiv hn H hH (QuotientGroup.mk σ : Equiv.Perm (Fin n) ⧸ H) :
        Finset (Fin n)) =
      {σ ⟨0, by omega⟩, σ ⟨1, by omega⟩} := by
  change ({σ ⟨0, by omega⟩, σ ⟨1, by omega⟩} : Finset (Fin n)) = _; rfl

private theorem twoSetStabilizerCosetEquiv_smul {n : ℕ} (hn : 2 ≤ n)
    (H : Subgroup (Equiv.Perm (Fin n)))
    (hH : ∀ σ : Equiv.Perm (Fin n),
      σ ∈ H ↔ ({σ ⟨0, by omega⟩, σ ⟨1, by omega⟩} : Finset (Fin n)) =
        {⟨0, by omega⟩, ⟨1, by omega⟩})
    (π : Equiv.Perm (Fin n)) (c : Equiv.Perm (Fin n) ⧸ H) :
    (twoSetStabilizerCosetEquiv hn H hH (π • c) : Finset (Fin n)) =
      π • (twoSetStabilizerCosetEquiv hn H hH c : Finset (Fin n)) := by
  induction c using QuotientGroup.induction_on with | H σ => ?_
  ext x
  simp only [MulAction.Quotient.smul_mk, smul_eq_mul, twoSetStabilizerCosetEquiv_mk,
    Finset.mem_smul_finset, Finset.mem_insert, Finset.mem_singleton, Equiv.Perm.smul_def,
    Equiv.Perm.coe_mul, Function.comp_apply]
  exact ⟨by rintro (rfl | rfl); exacts [⟨σ ⟨0, by omega⟩, Or.inl rfl, rfl⟩,
      ⟨σ ⟨1, by omega⟩, Or.inr rfl, rfl⟩],
    by rintro ⟨a, (rfl | rfl), rfl⟩; exacts [Or.inl rfl, Or.inr rfl]⟩

/-- `Equiv.Perm (Fin n)`-equivariant bijection from `Equiv.Perm (Fin n) ⧸ renameStabilizer
(pairSumInv K n hn)` to the set of `2`-element subsets of `Fin n`. -/
noncomputable def pairSumCosetEquiv [Nontrivial K] (n : ℕ) (hn : 2 ≤ n) :
    Equiv.Perm (Fin n) ⧸ MvPolynomial.renameStabilizer (pairSumInv K n hn) ≃
      {S : Finset (Fin n) // S.card = 2} :=
  twoSetStabilizerCosetEquiv hn _ (mem_renameStabilizer_pairSumInv_iff hn)

@[simp]
theorem pairSumCosetEquiv_mk [Nontrivial K] (n : ℕ) (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (pairSumCosetEquiv n hn (QuotientGroup.mk σ : Equiv.Perm (Fin n) ⧸
        MvPolynomial.renameStabilizer (pairSumInv K n hn)) : Finset (Fin n)) =
      {σ ⟨0, by omega⟩, σ ⟨1, by omega⟩} :=
  twoSetStabilizerCosetEquiv_mk hn _ (mem_renameStabilizer_pairSumInv_iff hn) σ

theorem pairSumCosetEquiv_smul [Nontrivial K] (n : ℕ) (hn : 2 ≤ n) (π : Equiv.Perm (Fin n))
    (c : Equiv.Perm (Fin n) ⧸ MvPolynomial.renameStabilizer (pairSumInv K n hn)) :
    (pairSumCosetEquiv n hn (π • c) : Finset (Fin n)) =
      π • (pairSumCosetEquiv n hn c : Finset (Fin n)) :=
  twoSetStabilizerCosetEquiv_smul hn _ (mem_renameStabilizer_pairSumInv_iff hn) π c

/-- `Equiv.Perm (Fin n)`-equivariant bijection from `Equiv.Perm (Fin n) ⧸ renameStabilizer
(pairProdInv K n hn)` to the set of `2`-element subsets of `Fin n`. -/
noncomputable def pairProdCosetEquiv [Nontrivial K] (n : ℕ) (hn : 2 ≤ n) :
    Equiv.Perm (Fin n) ⧸ MvPolynomial.renameStabilizer (pairProdInv K n hn) ≃
      {S : Finset (Fin n) // S.card = 2} :=
  twoSetStabilizerCosetEquiv hn _ (mem_renameStabilizer_pairProdInv_iff hn)

@[simp]
theorem pairProdCosetEquiv_mk [Nontrivial K] (n : ℕ) (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (pairProdCosetEquiv n hn (QuotientGroup.mk σ : Equiv.Perm (Fin n) ⧸
        MvPolynomial.renameStabilizer (pairProdInv K n hn)) : Finset (Fin n)) =
      {σ ⟨0, by omega⟩, σ ⟨1, by omega⟩} :=
  twoSetStabilizerCosetEquiv_mk hn _ (mem_renameStabilizer_pairProdInv_iff hn) σ

theorem pairProdCosetEquiv_smul [Nontrivial K] (n : ℕ) (hn : 2 ≤ n) (π : Equiv.Perm (Fin n))
    (c : Equiv.Perm (Fin n) ⧸ MvPolynomial.renameStabilizer (pairProdInv K n hn)) :
    (pairProdCosetEquiv n hn (π • c) : Finset (Fin n)) =
      π • (pairProdCosetEquiv n hn c : Finset (Fin n)) :=
  twoSetStabilizerCosetEquiv_smul hn _ (mem_renameStabilizer_pairProdInv_iff hn) π c

end Invariants

section ResultantFormulas

variable {K : Type*} [Field K]

-- Local `Fintype` instance on left coset quotients of subgroups of `Equiv.Perm (Fin n)`.
attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

private theorem prod_twoSubset_eq_prod_Ioi {M : Type*} [CommMonoid M] (n : ℕ)
    (h : {S : Finset (Fin n) // S.card = 2} → M) (g : Fin n → Fin n → M)
    (hval : ∀ i j : Fin n, (hij : i < j) → h ⟨{i, j}, Finset.card_pair hij.ne⟩ = g i j) :
    (∏ S : {S : Finset (Fin n) // S.card = 2}, h S) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, g i j := by
  classical
  let toSub : {p : Fin n × Fin n // p.1 < p.2} → {S : Finset (Fin n) // S.card = 2} :=
    fun p ↦ ⟨{p.val.1, p.val.2}, Finset.card_pair p.property.ne⟩
  have hbij : Function.Bijective toSub := by
    refine ⟨fun p q hpq ↦ ?_, fun ⟨S, hS⟩ ↦ ?_⟩
    · have hpq' : ({p.val.1, p.val.2} : Finset (Fin n)) = {q.val.1, q.val.2} :=
        congrArg Subtype.val hpq
      have hp1 : p.val.1 ∈ ({q.val.1, q.val.2} : Finset (Fin n)) := by rw [← hpq']; simp
      have hp2 : p.val.2 ∈ ({q.val.1, q.val.2} : Finset (Fin n)) := by rw [← hpq']; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
      apply Subtype.ext
      rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
      · exact (p.property.ne (h1.trans h2.symm)).elim
      · exact Prod.ext h1 h2
      · exact absurd (h1.symm ▸ h2.symm ▸ p.property : q.val.2 < q.val.1) q.property.asymm
      · exact (p.property.ne (h1.trans h2.symm)).elim
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · exact ⟨⟨(a, b), hlt⟩, rfl⟩
      · exact ⟨⟨(b, a), hlt⟩, Subtype.ext (Finset.pair_comm b a)⟩
  rw [← Fintype.prod_equiv (Equiv.ofBijective toSub hbij) (fun p ↦ g p.val.1 p.val.2) h
    (fun p ↦ (hval p.val.1 p.val.2 p.property).symm),
    ← Finset.prod_subtype (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2)
    (by simp) (fun p ↦ g p.1 p.2), Finset.prod_filter, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_filter]
  exact Finset.prod_congr (by ext j; simp) fun j _ ↦ rfl

private theorem sq_prod_Ioi_eq_prod_offDiag {M : Type*} [CommMonoid M] (n : ℕ)
    (g : Fin n → Fin n → M) (hg : ∀ i j, g i j = g j i) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, g i j) ^ 2 =
      ∏ i : Fin n, ∏ j : Fin n, if i = j then 1 else g i j := by
  classical
  have hlt : (∏ i : Fin n, ∏ j : Fin n, if i = j then (1 : M) else g i j) =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, g i j) *
        (∏ i : Fin n, ∏ j ∈ Finset.Iio i, g i j) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hpart : (Finset.univ : Finset (Fin n)) = insert i (Finset.Ioi i ∪ Finset.Iio i) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioi,
        Finset.mem_Iio, true_iff]
      rcases lt_trichotomy i j with h1 | rfl | h3
      · exact Or.inr (Or.inl h1)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h3)
    have hdisj : Disjoint (Finset.Ioi i) (Finset.Iio i) :=
      Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        simp only [Finset.mem_Ioi, Finset.mem_Iio] at hj1 hj2; omega
    conv_lhs => rw [hpart, Finset.prod_insert (by simp), Finset.prod_union hdisj]
    simp only [ite_true, one_mul]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_Ioi] at hj; simp [hj.ne]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_Iio] at hj; simp [hj.ne']
  have hswap : (∏ i : Fin n, ∏ j ∈ Finset.Iio i, g i j) =
      ∏ j : Fin n, ∏ i ∈ Finset.Ioi j, g j i := by
    rw [Finset.prod_sigma', Finset.prod_sigma']
    refine Finset.prod_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun p ↦ ⟨p.2, p.1⟩)
      (fun ⟨i, j⟩ h ↦ by simp_all) (fun ⟨j, i⟩ h ↦ by simp_all)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun ⟨i, j⟩ _ ↦ hg i j)
  rw [hlt, hswap, sq]

private theorem prod_diag_mul_offDiag {M : Type*} [CommMonoid M] (n : ℕ) (h : Fin n → Fin n → M) :
    (∏ i : Fin n, h i i) * (∏ i : Fin n, ∏ j : Fin n, if i = j then 1 else h i j) =
      ∏ i : Fin n, ∏ j : Fin n, h i j := by
  classical
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ h i j) (Finset.mem_univ i)]
  congr 1
  calc (∏ j : Fin n, if i = j then (1 : M) else h i j)
      = ∏ j ∈ Finset.univ, if j ∈ Finset.univ.erase i then h i j else 1 := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        by_cases hj : i = j <;> simp [hj, eq_comm]
    _ = ∏ j ∈ Finset.univ.erase i, h i j := Finset.prod_ite_mem_eq _ _

private theorem map_mapC_eq {E : Type*} [Field E] [Algebra K E] (p : K[X]) :
    (p.map (C : K →+* K[X])).map (mapRingHom (algebraMap K E)) =
      (p.map (algebraMap K E)).map (C : E →+* E[X]) := by
  ext k m
  simp [coeff_map]

private theorem map_eq_prod_X_sub_C_fin {f : K[X]} (hf : f.Monic)
    {n : ℕ} (hdeg : f.natDegree = n)
    (e₀ : f.rootSet f.SplittingField ≃ Fin f.natDegree) :
    f.map (algebraMap K f.SplittingField) =
      ∏ i : Fin n, (X - C (((e₀.trans (finCongr hdeg)).symm i : f.rootSet f.SplittingField) :
        f.SplittingField)) := by
  have hfac := (isRootEnumeration_numbering e₀.symm).map_eq_C_mul_prod_X_sub_C (by simp)
  rw [hf.leadingCoeff, map_one, C_1, one_mul] at hfac
  refine hfac.trans ?_
  rw [← Equiv.prod_comp (finCongr hdeg).symm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [finCongr_symm]

private theorem resultant_prod_X_sub_C_left' {A : Type*} [CommRing A] [IsDomain A] {n m : ℕ}
    (r : Fin n → A) (g : A[X]) (hg : g.natDegree ≤ m) :
    (∏ i : Fin n, (X - C (r i))).resultant g n m = ∏ i : Fin n, g.eval (r i) := by
  have hm : (∏ i : Fin n, (X - C (r i))).Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hdeg : (∏ i : Fin n, (X - C (r i))).natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]; simp
  have hlead : ∏ i : Fin n, (X - C (r i)).leadingCoeff ≠ 0 := by simp
  have h1 := resultant_prod_left Finset.univ (fun i ↦ X - C (r i)) g g.natDegree hlead le_rfl
  calc (∏ i : Fin n, (X - C (r i))).resultant g n m
      = (∏ i : Fin n, (X - C (r i))).resultant g (∏ i : Fin n, (X - C (r i))).natDegree m := by
        rw [hdeg]
    _ = (∏ i : Fin n, (X - C (r i))).resultant g (∏ i : Fin n, (X - C (r i))).natDegree
          g.natDegree := by
        rw [hm.resultant_of_le hg, hm.resultant_of_le le_rfl]
    _ = ∏ i : Fin n, (X - C (r i)).resultant g (X - C (r i)).natDegree g.natDegree := h1
    _ = ∏ i : Fin n, g.eval (r i) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ le_rfl]

private theorem map_resultant_eq_prod_eval {E : Type*} [Field E] [Algebra K E]
    {f : K[X]} {n m : ℕ} (α : Fin n → E)
    (hf_map : f.map (algebraMap K E) = ∏ i : Fin n, (X - C (α i)))
    (g : K[X][X]) (gE : E[X][X])
    (hg_map : g.map (mapRingHom (algebraMap K E)) = gE)
    (hdeg_g : gE.natDegree ≤ m) :
    ((f.map (C : K →+* K[X])).resultant g n m).map (algebraMap K E) =
      ∏ i : Fin n, gE.eval (C (α i)) := by
  let ψ : K[X] →+* E[X] := mapRingHom (algebraMap K E)
  have hfC_map : (f.map (C : K →+* K[X])).map ψ = ∏ i : Fin n, (X - C (C (α i)) : E[X][X]) := by
    rw [map_mapC_eq (E := E) f, hf_map, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Polynomial.map_sub, map_X, map_C]
  change ψ ((f.map (C : K →+* K[X])).resultant g n m) = _
  rw [← resultant_map_map _ _ n m ψ, hfC_map, hg_map]
  exact resultant_prod_X_sub_C_left' (fun i ↦ C (α i)) gE hdeg_g

/-- **Pair-sum resultant square identity**: over any field `K` with `ringChar K ≠ 2`,
for a monic separable polynomial `f : K[X]` of degree `n ≥ 2`,
`C ((2 : K) ^ n) * f.comp (C (2⁻¹ : K) * X) * (f.galoisResolvent (pairSumInv K n hn)) ^ 2 =
  (f.map C).resultant ((f.map C).comp (C X - X)) n n`. -/
theorem pairSum_galoisResolvent_sq_resultant (hchar : ringChar K ≠ 2) {f : K[X]} (hf : f.Monic)
    (hsep : f.Separable) {n : ℕ} (hn : 2 ≤ n) (hdeg : f.natDegree = n) :
    C ((2 : K) ^ n) * f.comp (C (2⁻¹ : K) * X) * (f.galoisResolvent (pairSumInv K n hn)) ^ 2 =
      (f.map C).resultant ((f.map C).comp (C X - X)) n n := by
  classical
  let E := f.SplittingField
  apply Polynomial.map_injective (algebraMap K E) (algebraMap K E).injective
  obtain ⟨e₀⟩ := nonempty_rootSet_equiv_fin hsep (SplittingField.splits f)
  let e : f.rootSet E ≃ Fin n := e₀.trans (finCongr hdeg)
  let α : Fin n → E := fun i ↦ ((e.symm i : f.rootSet E) : E)
  have hf_map : f.map (algebraMap K E) = ∏ i : Fin n, (X - C (α i)) :=
    map_eq_prod_X_sub_C_fin hf hdeg e₀
  have hres_Ioi :
      ((f.galoisResolvent (pairSumInv K n hn)).map (algebraMap K E)) =
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X - C (α i + α j)) := by
    rw [map_galoisResolvent_eq_prod hsep hdeg e (pairSumInv K n hn)]
    rw [Fintype.prod_equiv (pairSumCosetEquiv n hn) _
      (fun S : {S : Finset (Fin n) // S.card = 2} ↦ (X - C (∑ i ∈ S.val, α i)))
      (fun c ↦ by
        induction c using QuotientGroup.induction_on with | H σ => ?_
        have hne : σ ⟨0, by omega⟩ ≠ σ ⟨1, by omega⟩ := σ.injective.ne (by simp [Fin.ext_iff])
        rw [galoisResolventCosetVal_mk, pairSumCosetEquiv_mk, Finset.sum_pair hne, pairSumInv_def,
          map_add, MvPolynomial.rename_X, MvPolynomial.rename_X, map_add, MvPolynomial.aeval_X,
          MvPolynomial.aeval_X])]
    exact prod_twoSubset_eq_prod_Ioi n _ (fun i j ↦ X - C (α i + α j))
      fun i j hij ↦ by simp [Finset.sum_pair hij.ne]
  have hres_sq :
      ((f.galoisResolvent (pairSumInv K n hn)).map (algebraMap K E)) ^ 2 =
        ∏ i : Fin n, ∏ j : Fin n, if i = j then 1 else (X - C (α i + α j)) := by
    rw [hres_Ioi]
    exact sq_prod_Ioi_eq_prod_offDiag n (fun i j ↦ X - C (α i + α j)) fun i j ↦ by rw [add_comm]
  have hcomp_half :
      (C ((2 : K) ^ n) * f.comp (C (2⁻¹ : K) * X)).map (algebraMap K E) =
        ∏ i : Fin n, (X - C (α i + α i)) := by
    rw [Polynomial.map_mul, map_C, map_pow, map_ofNat, map_comp, hf_map, prod_comp,
      Polynomial.map_mul, map_C, map_inv₀, map_ofNat, map_X]
    simp_rw [sub_comp, X_comp, C_comp]
    have h2K : (2 : K) ≠ 0 := Ring.two_ne_zero hchar
    have h2 : (2 : E) ≠ 0 := fun h ↦
      h2K <| (algebraMap K E).injective (by rw [map_ofNat, map_zero, h])
    calc C ((2 : E) ^ n) * ∏ i : Fin n, (C (2⁻¹ : E) * X - C (α i))
        = (∏ _i : Fin n, C (2 : E)) * ∏ i : Fin n, (C (2⁻¹ : E) * X - C (α i)) := by
          simp [C_pow]
      _ = ∏ i : Fin n, (C (2 : E) * (C (2⁻¹ : E) * X - C (α i))) := Finset.prod_mul_distrib.symm
      _ = ∏ i : Fin n, (X - C (α i + α i)) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ h2, C_1, one_mul, ← C_mul, ← two_mul]
  have hrhs :
      ((f.map C).resultant ((f.map C).comp (C X - X)) n n).map (algebraMap K E) =
        (∏ i : Fin n, (X - C (α i + α i))) *
          ∏ i : Fin n, ∏ j : Fin n, if i = j then 1 else (X - C (α i + α j)) := by
    let ψ : K[X] →+* E[X] := mapRingHom (algebraMap K E)
    have hmap_comp : ((f.map (C : K →+* K[X])).comp (C X - X)).map ψ =
        (∏ j : Fin n, ((X - C (C (α j)) : E[X][X]).comp (C X - X))) := by
      rw [map_comp, map_mapC_eq (E := E) f, hf_map, Polynomial.map_prod, prod_comp]
      have hsub : (C X - X : K[X][X]).map ψ = C X - X := by
        rw [Polynomial.map_sub, map_X, Polynomial.map_C, show ψ X = X by simp [ψ]]
      rw [hsub]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [Polynomial.map_sub, map_X, map_C]
    have hdeg2 : (∏ j : Fin n, ((X - C (C (α j)) : E[X][X]).comp (C X - X))).natDegree ≤ n := by
      refine (natDegree_prod_le _ _).trans ?_
      calc ∑ j : Fin n, ((X - C (C (α j)) : E[X][X]).comp (C X - X)).natDegree
          ≤ ∑ _j : Fin n, 1 := Finset.sum_le_sum fun j _ ↦ ?_
        _ = n := by simp
      rw [sub_comp, X_comp, C_comp]
      exact (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
        (max_le (by simp) (by simp))) (by simp))
    rw [map_resultant_eq_prod_eval α hf_map _ _ hmap_comp hdeg2]
    have hprod_i (i : Fin n) :
        (∏ j : Fin n, ((X - C (C (α j)) : E[X][X]).comp (C X - X))).eval (C (α i)) =
          ∏ j : Fin n, (X - C (α i + α j)) := by
      simp only [eval_prod, eval_comp, eval_sub, eval_X, eval_C]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [map_add, sub_add_eq_sub_sub]
    simp_rw [hprod_i]
    exact (prod_diag_mul_offDiag n fun i j ↦ X - C (α i + α j)).symm
  rw [Polynomial.map_mul, Polynomial.map_pow, hcomp_half, hres_sq, hrhs]

/-- **Pair-product resultant square identity**: over any field `K`,
for a monic separable polynomial `f : K[X]` of degree `n ≥ 2`,
`(f.map C).resultant (C X - X ^ 2) n 2 * (f.galoisResolvent (pairProdInv K n hn)) ^ 2 =
  (f.map C).resultant (∑ k ∈ Finset.range (n + 1), C (C (f.coeff k) * X ^ k) * X ^ (n - k)) n n`.
-/
theorem pairProd_galoisResolvent_sq_resultant {f : K[X]} (hf : f.Monic)
    (hsep : f.Separable) {n : ℕ} (hn : 2 ≤ n) (hdeg : f.natDegree = n) :
    (f.map C).resultant (C X - X ^ 2) n 2 * (f.galoisResolvent (pairProdInv K n hn)) ^ 2 =
      (f.map C).resultant
        (∑ k ∈ Finset.range (n + 1), C (C (f.coeff k) * X ^ k) * X ^ (n - k)) n n := by
  classical
  let E := f.SplittingField
  apply Polynomial.map_injective (algebraMap K E) (algebraMap K E).injective
  obtain ⟨e₀⟩ := nonempty_rootSet_equiv_fin hsep (SplittingField.splits f)
  let e : f.rootSet E ≃ Fin n := e₀.trans (finCongr hdeg)
  let α : Fin n → E := fun i ↦ ((e.symm i : f.rootSet E) : E)
  have hf_map : f.map (algebraMap K E) = ∏ i : Fin n, (X - C (α i)) :=
    map_eq_prod_X_sub_C_fin hf hdeg e₀
  have hres_Ioi :
      ((f.galoisResolvent (pairProdInv K n hn)).map (algebraMap K E)) =
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X - C (α i * α j)) := by
    rw [map_galoisResolvent_eq_prod hsep hdeg e (pairProdInv K n hn)]
    rw [Fintype.prod_equiv (pairProdCosetEquiv n hn) _
      (fun S : {S : Finset (Fin n) // S.card = 2} ↦ (X - C (∏ i ∈ S.val, α i)))
      (fun c ↦ by
        induction c using QuotientGroup.induction_on with | H σ => ?_
        have hne : σ ⟨0, by omega⟩ ≠ σ ⟨1, by omega⟩ := σ.injective.ne (by simp [Fin.ext_iff])
        rw [galoisResolventCosetVal_mk, pairProdCosetEquiv_mk, Finset.prod_pair hne,
          pairProdInv_def, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X, map_mul,
          MvPolynomial.aeval_X, MvPolynomial.aeval_X])]
    exact prod_twoSubset_eq_prod_Ioi n _ (fun i j ↦ X - C (α i * α j))
      fun i j hij ↦ by simp [Finset.prod_pair hij.ne]
  have hres_sq :
      ((f.galoisResolvent (pairProdInv K n hn)).map (algebraMap K E)) ^ 2 =
        ∏ i : Fin n, ∏ j : Fin n, if i = j then 1 else (X - C (α i * α j)) := by
    rw [hres_Ioi]
    exact sq_prod_Ioi_eq_prod_offDiag n (fun i j ↦ X - C (α i * α j)) fun i j ↦ by rw [mul_comm]
  let ψ : K[X] →+* E[X] := mapRingHom (algebraMap K E)
  have hlhs1 :
      ((f.map C).resultant (C X - X ^ 2) n 2).map (algebraMap K E) =
        ∏ i : Fin n, (X - C (α i * α i)) := by
    have hmap2 : (C X - X ^ 2 : K[X][X]).map ψ = C X - X ^ 2 := by
      rw [Polynomial.map_sub, map_C, Polynomial.map_pow, map_X, show ψ X = X by simp [ψ]]
    have hdeg2 : (C X - X ^ 2 : E[X][X]).natDegree ≤ 2 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    rw [map_resultant_eq_prod_eval α hf_map _ _ hmap2 hdeg2]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [eval_sub, eval_C, eval_pow, eval_X, sq, ← C_mul]
  have hrhs_poly :
      (∑ k ∈ Finset.range (n + 1), C (C (f.coeff k) * X ^ k) * X ^ (n - k)).map ψ =
        ∑ k ∈ Finset.range (n + 1),
          C (C ((f.map (algebraMap K E)).coeff k) * X ^ k) * X ^ (n - k) := by
    simp only [Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcoeff0 : ψ (C (f.coeff k) * X ^ k) = C ((f.map (algebraMap K E)).coeff k) * X ^ k := by
      ext m; simp [ψ, coeff_map]
    rw [hcoeff0]
  have heval_rev (x : E) :
      (∑ k ∈ Finset.range (n + 1), C (C ((f.map (algebraMap K E)).coeff k) * X ^ k) *
          X ^ (n - k)).eval (C x) =
        ∏ j : Fin n, (X - C (x * α j)) := by
    let g : E[X] := f.map (algebraMap K E)
    have hdeg_g : g.natDegree = n := hf.natDegree_map (algebraMap K E) |>.trans hdeg
    have hsum : (∑ k ∈ Finset.range (n + 1),
          C (C (g.coeff k) * X ^ k) * X ^ (n - k)).eval (C x) =
        g.scaleRoots x := by
      change (evalRingHom (C x))
          (∑ k ∈ Finset.range (n + 1), C (C (g.coeff k) * X ^ k) * X ^ (n - k)) =
        g.scaleRoots x
      rw [map_sum]
      ext m
      simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X, coeff_scaleRoots, hdeg_g]
      change (∑ k ∈ Finset.range (n + 1), C (g.coeff k) * X ^ k * C x ^ (n - k)).coeff m = _
      have hterm (k : ℕ) : (C (g.coeff k) * X ^ k * C x ^ (n - k)).coeff m =
          if k = m then g.coeff m * x ^ (n - m) else 0 := by
        rw [← C_pow, mul_right_comm, ← C_mul, coeff_C_mul_X_pow]
        split_ifs <;> first | (subst_vars; rfl) | omega
      have hsum_coeff :
          (∑ k ∈ Finset.range (n + 1), C (g.coeff k) * X ^ k * C x ^ (n - k)).coeff m =
            ∑ k ∈ Finset.range (n + 1), if k = m then g.coeff m * x ^ (n - m) else 0 := by
        induction Finset.range (n + 1) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, coeff_add, hterm, ih, Finset.sum_insert ha]
      rw [hsum_coeff]
      by_cases hm : m ≤ n
      · simp [Finset.mem_range, Nat.lt_succ_of_le hm]
      · have hzero : g.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (hdeg_g ▸ lt_of_not_ge hm)
        simp [hzero]
    have hprod_scale : g.scaleRoots x = ∏ j : Fin n, (X - C (x * α j)) := by
      have hpr : (∏ j : Fin n, (X - C (α j))).scaleRoots x =
          ∏ j : Fin n, (X - C (x * α j)) := by
        induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha,
            mul_scaleRoots_of_noZeroDivisors, X_sub_C_scaleRoots, ih, mul_comm x (α a)]
      change (f.map (algebraMap K E)).scaleRoots x = _
      rwa [hf_map]
    exact hsum.trans hprod_scale
  have hrhs :
      ((f.map C).resultant
        (∑ k ∈ Finset.range (n + 1), C (C (f.coeff k) * X ^ k) * X ^ (n - k)) n n).map
          (algebraMap K E) =
        (∏ i : Fin n, (X - C (α i * α i))) *
          ∏ i : Fin n, ∏ j : Fin n, if i = j then 1 else (X - C (α i * α j)) := by
    have hdeg2 : (∑ k ∈ Finset.range (n + 1),
        C (C ((f.map (algebraMap K E)).coeff k) * X ^ k) * X ^ (n - k)).natDegree ≤ n := by
      refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    rw [map_resultant_eq_prod_eval α hf_map _ _ hrhs_poly hdeg2]
    simp_rw [heval_rev]
    exact (prod_diag_mul_offDiag n fun i j ↦ X - C (α i * α j)).symm
  rw [Polynomial.map_mul, Polynomial.map_pow, hlhs1, hres_sq, hrhs]

end ResultantFormulas

section SharpnessWitness

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- Over `ℚ`, `(X ^ 4 + 1).galoisResolvent (pairSumInv ℚ 4 (by decide))` equals
`X ^ 2 * (X ^ 2 - 2) * (X ^ 2 + 2)`. -/
theorem galoisResolvent_pairSumInv_X_pow_four_add_one :
    (X ^ 4 + 1 : ℚ[X]).galoisResolvent (pairSumInv ℚ 4 (by decide)) =
      X ^ 2 * (X ^ 2 - 2) * (X ^ 2 + 2) := by
  classical
  let E := (X ^ 4 + 1 : ℚ[X]).SplittingField
  apply Polynomial.map_injective (algebraMap ℚ E) (algebraMap ℚ E).injective
  have hf : (X ^ 4 + 1 : ℚ[X]).Monic := by monicity!
  have hsep : (X ^ 4 + 1 : ℚ[X]).Separable := TauCeti.irreducible_X_pow_four_add_one.separable
  have hdeg : (X ^ 4 + 1 : ℚ[X]).natDegree = 4 := by compute_degree!
  obtain ⟨e₀⟩ := nonempty_rootSet_equiv_fin hsep (SplittingField.splits _)
  let e : (X ^ 4 + 1 : ℚ[X]).rootSet E ≃ Fin 4 := e₀.trans (finCongr hdeg)
  let α : Fin 4 → E := fun i ↦ ((e.symm i : (X ^ 4 + 1 : ℚ[X]).rootSet E) : E)
  have hf_map : (X ^ 4 + 1 : ℚ[X]).map (algebraMap ℚ E) = ∏ i : Fin 4, (X - C (α i)) :=
    map_eq_prod_X_sub_C_fin hf hdeg e₀
  have hvieta : (X - C (α 0)) * (X - C (α 1)) * (X - C (α 2)) * (X - C (α 3)) = X ^ 4 + 1 := by
    have hp : (∏ i : Fin 4, (X - C (α i))) =
        (X - C (α 0)) * (X - C (α 1)) * (X - C (α 2)) * (X - C (α 3)) := by
      simp [Fin.prod_univ_four, mul_assoc]
    rw [← hp, ← hf_map]; simp
  have hexp : (X - C (α 0)) * (X - C (α 1)) * (X - C (α 2)) * (X - C (α 3)) =
      X ^ 4 - C (α 0 + α 1 + α 2 + α 3) * X ^ 3 +
      C (α 0 * α 1 + α 0 * α 2 + α 0 * α 3 + α 1 * α 2 + α 1 * α 3 + α 2 * α 3) * X ^ 2 -
      C (α 0 * α 1 * α 2 + α 0 * α 1 * α 3 + α 0 * α 2 * α 3 + α 1 * α 2 * α 3) * X +
      C (α 0 * α 1 * α 2 * α 3) := by
    simp only [map_add, map_mul]; ring
  have hs1 : α 0 + α 1 + α 2 + α 3 = 0 := by
    have h3 := congrArg (·.coeff 3) (hexp.symm.trans hvieta)
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X, coeff_one] at h3
    norm_num at h3; exact sub_eq_zero.mp (by linear_combination -h3)
  have hs2 : α 0 * α 1 + α 0 * α 2 + α 0 * α 3 + α 1 * α 2 + α 1 * α 3 + α 2 * α 3 = 0 := by
    have h2 := congrArg (·.coeff 2) (hexp.symm.trans hvieta)
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X, coeff_one] at h2
    norm_num at h2; exact h2
  have hs3 : α 0 * α 1 * α 2 + α 0 * α 1 * α 3 + α 0 * α 2 * α 3 + α 1 * α 2 * α 3 = 0 := by
    have h1 := congrArg (·.coeff 1) (hexp.symm.trans hvieta)
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X, coeff_one] at h1
    norm_num at h1
    exact neg_eq_zero.mp (by rw [← h1]; ring)
  have hα0 : α 0 ^ 4 = -1 := by
    have hr := aeval_eq_zero_of_mem_rootSet (e.symm 0).property
    simpa [α, add_eq_zero_iff_eq_neg] using hr
  have hres_prod :
      ((X ^ 4 + 1 : ℚ[X]).galoisResolvent (pairSumInv ℚ 4 (by decide))).map (algebraMap ℚ E) =
        (X - C (α 0 + α 1)) * (X - C (α 0 + α 2)) * (X - C (α 0 + α 3)) *
          (X - C (α 1 + α 2)) * (X - C (α 1 + α 3)) * (X - C (α 2 + α 3)) := by
    rw [map_galoisResolvent_eq_prod hsep hdeg e (pairSumInv ℚ 4 (by decide))]
    have hprod_coset :
        (∏ c : Equiv.Perm (Fin 4) ⧸ MvPolynomial.renameStabilizer (pairSumInv ℚ 4 (by decide)),
            (X - C (galoisResolventCosetVal e (pairSumInv ℚ 4 (by decide)) c))) =
          ∏ S : {S : Finset (Fin 4) // S.card = 2}, (X - C (∑ i ∈ S.val, α i)) := by
      refine Fintype.prod_equiv (pairSumCosetEquiv 4 (by decide)) _ _ fun c ↦ ?_
      induction c using QuotientGroup.induction_on with | H σ => ?_
      have hne : σ ⟨0, by omega⟩ ≠ σ ⟨1, by omega⟩ := σ.injective.ne (by decide)
      rw [galoisResolventCosetVal_mk, pairSumCosetEquiv_mk, Finset.sum_pair hne, pairSumInv_def,
        map_add, MvPolynomial.rename_X, MvPolynomial.rename_X, map_add, MvPolynomial.aeval_X,
        MvPolynomial.aeval_X]
    exact hprod_coset.trans ((prod_twoSubset_eq_prod_Ioi 4 _ (fun i j ↦ X - C (α i + α j))
      (fun i j hij ↦ by simp [Finset.sum_pair hij.ne])).trans (TauCeti.prod_prod_Ioi_four _))
  have hp0 : (X - C (α 0 + α 1)) * (X - C (α 2 + α 3)) = X ^ 2 - C ((α 0 + α 1) ^ 2) := by
    rw [show α 2 + α 3 = -(α 0 + α 1) from eq_neg_of_add_eq_zero_right (by linear_combination hs1)]
    simp only [C_neg, sub_neg_eq_add, C_pow]; ring
  have hp1 : (X - C (α 0 + α 2)) * (X - C (α 1 + α 3)) = X ^ 2 - C ((α 0 + α 2) ^ 2) := by
    rw [show α 1 + α 3 = -(α 0 + α 2) from eq_neg_of_add_eq_zero_right (by linear_combination hs1)]
    simp only [C_neg, sub_neg_eq_add, C_pow]; ring
  have hp2 : (X - C (α 0 + α 3)) * (X - C (α 1 + α 2)) = X ^ 2 - C ((α 0 + α 3) ^ 2) := by
    rw [show α 1 + α 2 = -(α 0 + α 3) from eq_neg_of_add_eq_zero_right (by linear_combination hs1)]
    simp only [C_neg, sub_neg_eq_add, C_pow]; ring
  let u₁ := (α 0 + α 1) ^ 2
  let u₂ := (α 0 + α 2) ^ 2
  let u₃ := (α 0 + α 3) ^ 2
  have hv2 : (α 0 + α 1) * (α 0 + α 2) + (α 0 + α 1) * (α 0 + α 3) +
      (α 0 + α 2) * (α 0 + α 3) = 2 * α 0 ^ 2 := by
    have h0 : α 1 + α 2 + α 3 = -α 0 := eq_neg_of_add_eq_zero_right (by linear_combination hs1)
    have h1 : α 1 * α 2 + α 1 * α 3 + α 2 * α 3 =
        -(α 0 * (α 1 + α 2 + α 3)) := by linear_combination hs2
    calc (α 0 + α 1) * (α 0 + α 2) + (α 0 + α 1) * (α 0 + α 3) +
          (α 0 + α 2) * (α 0 + α 3)
        = 3 * α 0 ^ 2 + 2 * α 0 * (α 1 + α 2 + α 3) +
            (α 1 * α 2 + α 1 * α 3 + α 2 * α 3) := by ring
      _ = 3 * α 0 ^ 2 + 2 * α 0 * (-α 0) + (-(α 0 * (-α 0))) := by rw [h1, h0]
      _ = 2 * α 0 ^ 2 := by ring
  have hv3 : (α 0 + α 1) * (α 0 + α 2) * (α 0 + α 3) = 0 := by
    have h0 : α 1 + α 2 + α 3 = -α 0 := eq_neg_of_add_eq_zero_right (by linear_combination hs1)
    have h1 : α 1 * α 2 + α 1 * α 3 + α 2 * α 3 =
        -(α 0 * (α 1 + α 2 + α 3)) := by linear_combination hs2
    have h2 : α 1 * α 2 * α 3 =
        -(α 0 * (α 1 * α 2 + α 1 * α 3 + α 2 * α 3)) := by linear_combination hs3
    calc (α 0 + α 1) * (α 0 + α 2) * (α 0 + α 3)
        = α 0 ^ 3 + α 0 ^ 2 * (α 1 + α 2 + α 3) +
            α 0 * (α 1 * α 2 + α 1 * α 3 + α 2 * α 3) + α 1 * α 2 * α 3 := by ring
      _ = α 0 ^ 3 + α 0 ^ 2 * (-α 0) + α 0 * (-(α 0 * (-α 0))) +
            (-(α 0 * (-(α 0 * (-α 0))))) := by rw [h2, h1, h0]
      _ = 0 := by ring
  have hu1 : u₁ + u₂ + u₃ = 0 := by
    have h0 : α 1 + α 2 + α 3 = -α 0 := eq_neg_of_add_eq_zero_right (by linear_combination hs1)
    have h1 : α 1 * α 2 + α 1 * α 3 + α 2 * α 3 =
        -(α 0 * (α 1 + α 2 + α 3)) := by linear_combination hs2
    dsimp [u₁, u₂, u₃]
    calc (α 0 + α 1) ^ 2 + (α 0 + α 2) ^ 2 + (α 0 + α 3) ^ 2
        = 3 * α 0 ^ 2 + 2 * α 0 * (α 1 + α 2 + α 3) +
            (α 1 + α 2 + α 3) ^ 2 - 2 * (α 1 * α 2 + α 1 * α 3 + α 2 * α 3) := by ring
      _ = 3 * α 0 ^ 2 + 2 * α 0 * (-α 0) + (-α 0) ^ 2 - 2 * (-(α 0 * (-α 0))) := by
          rw [h1, h0]
      _ = 0 := by ring
  have hu2 : u₁ * u₂ + u₁ * u₃ + u₂ * u₃ = -4 := by
    have h_id : u₁ * u₂ + u₁ * u₃ + u₂ * u₃ =
        ((α 0 + α 1) * (α 0 + α 2) + (α 0 + α 1) * (α 0 + α 3) +
          (α 0 + α 2) * (α 0 + α 3)) ^ 2 -
        2 * ((α 0 + α 1) * (α 0 + α 2) * (α 0 + α 3)) *
          ((α 0 + α 1) + (α 0 + α 2) + (α 0 + α 3)) := by
      dsimp [u₁, u₂, u₃]; ring
    rw [h_id, hv2, hv3, mul_zero, zero_mul, sub_zero]
    linear_combination (4 : E) * hα0
  have hu3 : u₁ * u₂ * u₃ = 0 := by
    have h_id : u₁ * u₂ * u₃ = ((α 0 + α 1) * (α 0 + α 2) * (α 0 + α 3)) ^ 2 := by
      dsimp [u₁, u₂, u₃]; ring
    rw [h_id, hv3]; simp
  rw [hres_prod]
  calc (X - C (α 0 + α 1)) * (X - C (α 0 + α 2)) * (X - C (α 0 + α 3)) *
        (X - C (α 1 + α 2)) * (X - C (α 1 + α 3)) * (X - C (α 2 + α 3))
      = ((X - C (α 0 + α 1)) * (X - C (α 2 + α 3))) *
          ((X - C (α 0 + α 2)) * (X - C (α 1 + α 3))) *
          ((X - C (α 0 + α 3)) * (X - C (α 1 + α 2))) := by ring
    _ = (X ^ 2 - C u₁) * (X ^ 2 - C u₂) * (X ^ 2 - C u₃) := by rw [hp0, hp1, hp2]
    _ = X ^ 6 - C (u₁ + u₂ + u₃) * X ^ 4 + C (u₁ * u₂ + u₁ * u₃ + u₂ * u₃) * X ^ 2 -
          C (u₁ * u₂ * u₃) := by simp only [map_add, map_mul]; ring
    _ = X ^ 6 - C (4 : E) * X ^ 2 := by
          rw [hu1, hu2, hu3, map_neg, C_0, zero_mul, sub_zero, map_ofNat]; ring
    _ = (X ^ 2 * (X ^ 2 - 2) * (X ^ 2 + 2) : ℚ[X]).map (algebraMap ℚ E) := by
          simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
            map_X, Polynomial.map_ofNat]
          rw [show (4 : E) = (2 : E) * 2 by norm_num, C_mul, C_ofNat]; ring

/-- The pair-sum resolvent of `X ^ 4 + 1` over `ℚ` is not separable, because `X ^ 2` divides it. -/
theorem not_separable_galoisResolvent_pairSumInv_X_pow_four_add_one :
    ¬ ((X ^ 4 + 1 : ℚ[X]).galoisResolvent (pairSumInv ℚ 4 (by decide))).Separable := by
  rw [galoisResolvent_pairSumInv_X_pow_four_add_one]
  intro hsep
  exact not_isUnit_X (hsep.squarefree X (by rw [mul_assoc, ← sq]; exact dvd_mul_right _ _))

private lemma irreducible_X_sq_sub_two_rat : Irreducible (X ^ 2 - 2 : ℚ[X]) := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by
    change (X ^ 2 - (2 : ℚ[X])).natDegree ∈ Finset.Icc 1 3
    rw [show (2 : ℚ[X]) = C 2 from rfl, natDegree_X_pow_sub_C]; decide) fun x hx ↦ ?_
  have hx2 : x ^ 2 = 2 := by simpa [sub_eq_zero] using hx
  have hsq : x.num ^ 2 = 2 * (x.den : ℤ) ^ 2 := by
    have hq := congrArg (fun q : ℚ ↦ q * (x.den : ℚ) ^ 2) hx2
    have hnum : x * (x.den : ℚ) = (x.num : ℚ) := Rat.mul_den_eq_num x
    have hl : (x * (x.den : ℚ)) ^ 2 = x ^ 2 * (x.den : ℚ) ^ 2 := by ring
    rw [← hl, hnum] at hq
    exact_mod_cast hq
  have h2dvd : (2 : ℕ) ∣ x.num.natAbs ^ 2 := by
    have h1 := congrArg Int.natAbs hsq
    rw [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_pow] at h1
    exact ⟨x.den ^ 2, by simpa using h1⟩
  have h2num : (2 : ℕ) ∣ x.num.natAbs := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd
  obtain ⟨k, hk⟩ := h2num
  have h2den : (2 : ℕ) ∣ x.den ^ 2 := by
    have h1 := congrArg Int.natAbs hsq
    rw [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_pow, hk] at h1
    have h1' : 4 * k ^ 2 = 2 * x.den ^ 2 := by simpa [mul_pow] using h1
    exact ⟨k ^ 2, by omega⟩
  have h2den1 : (2 : ℕ) ∣ x.den := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2den
  exact Nat.Prime.not_dvd_one Nat.prime_two
    (x.reduced ▸ Nat.dvd_gcd (hk ▸ dvd_mul_right 2 k) h2den1)

private lemma irreducible_X_sq_add_two_rat : Irreducible (X ^ 2 + 2 : ℚ[X]) := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by
    change (X ^ 2 + (2 : ℚ[X])).natDegree ∈ Finset.Icc 1 3
    rw [show (2 : ℚ[X]) = C 2 from rfl, natDegree_X_pow_add_C]; decide) fun x hx ↦ ?_
  have hx2 : x ^ 2 + 2 = 0 := by simpa using hx
  nlinarith [sq_nonneg x]

/-- The pair-sum resolvent of `X ^ 4 + 1` over `ℚ` has exactly `2` multiplicity-one monic
separable irreducible factors (namely `X ^ 2 - 2` and `X ^ 2 + 2`). -/
theorem natCard_galoisResolventSimpleFactor_pairSumInv_X_pow_four_add_one :
    Nat.card ((X ^ 4 + 1 : ℚ[X]).GaloisResolventSimpleFactor (pairSumInv ℚ 4 (by decide))) =
      2 := by
  classical
  have hres := galoisResolvent_pairSumInv_X_pow_four_add_one
  let p₁ : ℚ[X] := X ^ 2 - 2
  let p₂ : ℚ[X] := X ^ 2 + 2
  have hp₁_m : p₁.Monic := monic_X_pow_sub_C 2 (by norm_num)
  have hp₂_m : p₂.Monic := monic_X_pow_add_C 2 (by norm_num)
  have hp₁_irr : Irreducible p₁ := irreducible_X_sq_sub_two_rat
  have hp₂_irr : Irreducible p₂ := irreducible_X_sq_add_two_rat
  have hX_irr : Irreducible (X : ℚ[X]) := irreducible_X
  have hp₁_ne : p₁ ≠ p₂ := fun h ↦ by
    have := congrArg (eval 0) h; norm_num [p₁, p₂] at this
  have hp₁p₂ : ¬ p₁ ∣ p₂ := fun h ↦ hp₁_ne (eq_of_monic_of_associated hp₁_m hp₂_m
    (hp₁_irr.associated_of_dvd hp₂_irr h))
  have hp₂p₁ : ¬ p₂ ∣ p₁ := fun h ↦ hp₁_ne.symm (eq_of_monic_of_associated hp₂_m hp₁_m
    (hp₂_irr.associated_of_dvd hp₁_irr h))
  have hmem (q : (X ^ 4 + 1 : ℚ[X]).GaloisResolventSimpleFactor (pairSumInv ℚ 4 (by decide))) :
      (q : ℚ[X]) = p₁ ∨ (q : ℚ[X]) = p₂ := by
    have hdvd : (q : ℚ[X]) ∣ X ^ 2 * p₁ * p₂ := by simpa [p₁, p₂, ← hres] using q.dvd
    rcases q.irreducible.prime.dvd_or_dvd hdvd with hXp1 | hp2
    · rcases q.irreducible.prime.dvd_or_dvd hXp1 with hX2 | hp1
      · have hqX : (q : ℚ[X]) ∣ X := q.irreducible.prime.dvd_of_dvd_pow hX2
        have hq_eq : (q : ℚ[X]) = X :=
          eq_of_monic_of_associated q.monic monic_X (q.irreducible.associated_of_dvd hX_irr hqX)
        exfalso
        have hqsq : (q : ℚ[X]) ^ 2 ∣ X ^ 2 * (X ^ 2 - 2) * (X ^ 2 + 2) := by
          rw [hq_eq, mul_assoc]; exact dvd_mul_right _ _
        have hnsq : ¬ (q : ℚ[X]) ^ 2 ∣ X ^ 2 * (X ^ 2 - 2) * (X ^ 2 + 2) :=
          hres ▸ q.not_sq_dvd
        exact hnsq hqsq
      · exact Or.inl (eq_of_monic_of_associated q.monic hp₁_m
          (q.irreducible.associated_of_dvd hp₁_irr hp1))
    · exact Or.inr (eq_of_monic_of_associated q.monic hp₂_m
        (q.irreducible.associated_of_dvd hp₂_irr hp2))
  have hp₁_nsq : ¬ p₁ ^ 2 ∣ (X ^ 4 + 1 : ℚ[X]).galoisResolvent (pairSumInv ℚ 4 (by decide)) := by
    rw [hres]
    intro hsq
    have hd1 : p₁ ∣ X ^ 2 * p₂ := by
      have hsq' : p₁ * p₁ ∣ p₁ * (X ^ 2 * p₂) := by
        calc p₁ * p₁ = p₁ ^ 2 := (sq p₁).symm
          _ ∣ X ^ 2 * p₁ * p₂ := hsq
          _ = p₁ * (X ^ 2 * p₂) := by ring
      exact (mul_dvd_mul_iff_left hp₁_irr.ne_zero).mp hsq'
    rcases hp₁_irr.prime.dvd_or_dvd hd1 with hX2 | hp2
    · have hp1X : p₁ ∣ X := hp₁_irr.prime.dvd_of_dvd_pow hX2
      have hdeg : p₁.natDegree ≤ (X : ℚ[X]).natDegree := natDegree_le_of_dvd hp1X X_ne_zero
      rw [show p₁ = X ^ 2 - C 2 from rfl, natDegree_X_pow_sub_C, natDegree_X] at hdeg
      omega
    · exact hp₁p₂ hp2
  have hp₂_nsq : ¬ p₂ ^ 2 ∣ (X ^ 4 + 1 : ℚ[X]).galoisResolvent (pairSumInv ℚ 4 (by decide)) := by
    rw [hres]
    intro hsq
    have hd1 : p₂ ∣ X ^ 2 * p₁ := by
      have hsq' : p₂ * p₂ ∣ p₂ * (X ^ 2 * p₁) := by
        calc p₂ * p₂ = p₂ ^ 2 := (sq p₂).symm
          _ ∣ X ^ 2 * p₁ * p₂ := hsq
          _ = p₂ * (X ^ 2 * p₁) := by ring
      exact (mul_dvd_mul_iff_left hp₂_irr.ne_zero).mp hsq'
    rcases hp₂_irr.prime.dvd_or_dvd hd1 with hX2 | hp1
    · have hp2X : p₂ ∣ X := hp₂_irr.prime.dvd_of_dvd_pow hX2
      have hdeg : p₂.natDegree ≤ (X : ℚ[X]).natDegree := natDegree_le_of_dvd hp2X X_ne_zero
      rw [show p₂ = X ^ 2 + C 2 from rfl, natDegree_X_pow_add_C, natDegree_X] at hdeg
      omega
    · exact hp₂p₁ hp1
  let q₁ : (X ^ 4 + 1 : ℚ[X]).GaloisResolventSimpleFactor (pairSumInv ℚ 4 (by decide)) :=
    GaloisResolventSimpleFactor.ofCharZero hp₁_m hp₁_irr
      (by rw [hres]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hp₁_nsq
  let q₂ : (X ^ 4 + 1 : ℚ[X]).GaloisResolventSimpleFactor (pairSumInv ℚ 4 (by decide)) :=
    GaloisResolventSimpleFactor.ofCharZero hp₂_m hp₂_irr
      (by rw [hres]; exact dvd_mul_left _ _) hp₂_nsq
  have eqv : (X ^ 4 + 1 : ℚ[X]).GaloisResolventSimpleFactor (pairSumInv ℚ 4 (by decide)) ≃ Bool :=
    { toFun := fun q ↦ decide ((q : ℚ[X]) = p₁)
      invFun := fun b ↦ if b then q₁ else q₂
      left_inv := fun q ↦ by
        rcases hmem q with h | h
        · simp [h, Subtype.ext_iff, q₁]
        · apply Subtype.ext
          simp [h, hp₁_ne.symm, q₂]
      right_inv := fun b ↦ by
        cases b
        · simp [q₂, hp₁_ne.symm]
        · simp [q₁] }
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The Galois group of `X ^ 4 + 1` over `ℚ` has `3` orbits on the `6` cosets of the pair-sum
stabilizer (two orbits of size `2` and one orbit of size `2` colliding at `0`). -/
theorem natCard_orbitQuotient_pairSumInv_X_pow_four_add_one
    (e : (X ^ 4 + 1 : ℚ[X]).rootSet (X ^ 4 + 1 : ℚ[X]).SplittingField ≃ Fin 4) :
    let _ : Fact (((X ^ 4 + 1 : ℚ[X]).map
        (algebraMap ℚ (X ^ 4 + 1 : ℚ[X]).SplittingField)).Splits) :=
      ⟨SplittingField.splits _⟩
    Nat.card (MulAction.orbitRel.Quotient
      ((Gal.galActionHom (X ^ 4 + 1 : ℚ[X]) (X ^ 4 + 1 : ℚ[X]).SplittingField).range.map
        e.permCongrHom.toMonoidHom)
      (Equiv.Perm (Fin 4) ⧸ MvPolynomial.renameStabilizer (pairSumInv ℚ 4 (by decide)))) = 3 := by
  classical
  let _ : Fact (((X ^ 4 + 1 : ℚ[X]).map
      (algebraMap ℚ (X ^ 4 + 1 : ℚ[X]).SplittingField)).Splits) :=
    ⟨SplittingField.splits _⟩
  let E := (X ^ 4 + 1 : ℚ[X]).SplittingField
  let G := (Gal.galActionHom (X ^ 4 + 1 : ℚ[X]) E).range.map e.permCongrHom.toMonoidHom
  have hV4 : TauCeti.HasGaloisLabel (X ^ 4 + 1 : ℚ[X])
      ⟨1, by rw [TauCeti.numTransitiveGroups_four]; decide⟩ :=
    TauCeti.hasGaloisLabel_X_pow_four_add_one
  have htr := hV4.transitiveGroupLabel e
  rw [TauCeti.transitiveGroupLabel_iff] at htr
  obtain ⟨τ, hτ⟩ := htr
  let K4 := Subgroup.closure {Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3,
    Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2}
  have hK4 : TauCeti.referenceSubgroup 4
      ⟨1, by rw [TauCeti.numTransitiveGroups_four]; decide⟩ = K4 :=
    TauCeti.referenceSubgroup_four_one_eq_closure
  rw [hK4] at hτ
  let φ : G ≃* K4 :=
    (MulAut.conj τ).subgroupMap G |>.trans (MulEquiv.subgroupCongr hτ)
  let eqvX : (Equiv.Perm (Fin 4) ⧸ MvPolynomial.renameStabilizer (pairSumInv ℚ 4 (by decide))) ≃
      {S : Finset (Fin 4) // S.card = 2} :=
    (pairSumCosetEquiv 4 (by decide)).trans
      { toFun := fun S ↦ ⟨τ • S.val, by simp [S.property]⟩
        invFun := fun S ↦ ⟨τ⁻¹ • S.val, by simp [S.property]⟩
        left_inv := fun S ↦ Subtype.ext (inv_smul_smul τ S.val)
        right_inv := fun S ↦ Subtype.ext (smul_inv_smul τ S.val) }
  let _ : MulAction K4 {S : Finset (Fin 4) // S.card = 2} :=
    { smul := fun g S ↦ ⟨(g : Equiv.Perm (Fin 4)) • S.val, by simp [S.property]⟩
      one_smul := fun S ↦ Subtype.ext (by
        change ((1 : K4) : Equiv.Perm (Fin 4)) • S.val = S.val
        rw [OneMemClass.coe_one, one_smul])
      mul_smul := fun g h S ↦ Subtype.ext (mul_smul (g : Equiv.Perm (Fin 4)) h S.val) }
  let heqv_orb : MulAction.orbitRel.Quotient G
        (Equiv.Perm (Fin 4) ⧸ MvPolynomial.renameStabilizer (pairSumInv ℚ 4 (by decide))) ≃
      MulAction.orbitRel.Quotient K4 {S : Finset (Fin 4) // S.card = 2} :=
    TauCeti.MulAction.orbitRelQuotientCongr φ eqvX fun g c ↦ Subtype.ext <| by
      change τ • (pairSumCosetEquiv 4 (by decide) ((g : Equiv.Perm (Fin 4)) • c) : Finset (Fin 4)) =
        ((τ * (g : Equiv.Perm (Fin 4)) * τ⁻¹) : Equiv.Perm (Fin 4)) •
          (τ • (pairSumCosetEquiv 4 (by decide) c : Finset (Fin 4)))
      rw [pairSumCosetEquiv_smul, ← mul_smul, ← mul_smul, inv_mul_cancel_right]
  rw [Nat.card_congr heqv_orb]
  let g₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  let g₂ : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
  let g₃ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  have hg₁ : g₁ ∈ K4 := Subgroup.subset_closure (by simp [g₁])
  have hg₂ : g₂ ∈ K4 := Subgroup.subset_closure (by simp [g₂])
  have hg₃ : g₃ ∈ K4 := by
    have hmul : g₁ * g₂ = g₃ := by decide
    rw [← hmul]; exact K4.mul_mem hg₁ hg₂
  let cls : {S : Finset (Fin 4) // S.card = 2} → Fin 3 := fun S ↦
    if (S.val = {0, 1} ∨ S.val = {2, 3}) then 0
    else if (S.val = {0, 2} ∨ S.val = {1, 3}) then 1 else 2
  have hinv_gen (σ : Equiv.Perm (Fin 4)) (hσ : σ = g₁ ∨ σ = g₂)
      (S : {S : Finset (Fin 4) // S.card = 2}) :
      cls ⟨σ • S.val, by simp [S.property]⟩ = cls S := by
    obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp S.property
    have hS : S = ⟨{a, b}, by rw [← hSab]; exact S.property⟩ := Subtype.ext hSab
    rw [hS]
    have hcheck : ∀ τ : Equiv.Perm (Fin 4), (τ = g₁ ∨ τ = g₂) → ∀ x y : Fin 4, x ≠ y →
        (if (τ • ({x, y} : Finset (Fin 4)) = {0, 1} ∨
              τ • ({x, y} : Finset (Fin 4)) = {2, 3}) then (0 : Fin 3)
          else if (τ • ({x, y} : Finset (Fin 4)) = {0, 2} ∨
              τ • ({x, y} : Finset (Fin 4)) = {1, 3}) then 1 else 2) =
        (if (({x, y} : Finset (Fin 4)) = {0, 1} ∨ ({x, y} : Finset (Fin 4)) = {2, 3}) then 0
          else if (({x, y} : Finset (Fin 4)) = {0, 2} ∨
              ({x, y} : Finset (Fin 4)) = {1, 3}) then 1 else 2) := by
      rintro τ (rfl | rfl) x y hxy <;> fin_cases x <;> fin_cases y <;>
        first | exact absurd rfl hxy | decide
    exact hcheck σ hσ a b hab
  have hinv_K4 (g : K4) (S : {S : Finset (Fin 4) // S.card = 2}) : cls (g • S) = cls S := by
    obtain ⟨g, hg⟩ := g
    induction hg using Subgroup.closure_induction generalizing S with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      exact hinv_gen x hx S
    | one => exact congrArg cls (Subtype.ext (one_smul _ _))
    | mul x y hx hy ihx ihy =>
      have hmul : cls ⟨(x * y) • S.val, by simp [S.property]⟩ =
          cls ((⟨x, hx⟩ : K4) • (⟨y • S.val, by simp [S.property]⟩ : {S : Finset
              (Fin 4) // S.card = 2})) :=
        congrArg cls (Subtype.ext (mul_smul x y S.val))
      rw [show (⟨x * y, K4.mul_mem hx hy⟩ : K4) • S =
          ⟨(x * y) • S.val, by simp [S.property]⟩ from rfl,
        hmul, ihx]
      exact ihy S
    | inv x hx ihx =>
      have h := ihx ⟨x⁻¹ • S.val, by simp [S.property]⟩
      have h' : (⟨x, hx⟩ : K4) • (⟨x⁻¹ • S.val, by simp [S.property]⟩ : {S : Finset
          (Fin 4) // S.card = 2}) =
          S :=
        Subtype.ext (by
          change x • (x⁻¹ • S.val) = S.val
          rw [smul_inv_smul])
      rw [h'] at h
      exact h.symm
  let rep : Fin 3 → {S : Finset (Fin 4) // S.card = 2} := fun i ↦
    match i with
    | 0 => ⟨{0, 1}, by decide⟩
    | 1 => ⟨{0, 2}, by decide⟩
    | 2 => ⟨{0, 3}, by decide⟩
  have hcls_rep (i : Fin 3) : cls (rep i) = i := by fin_cases i <;> decide
  have hsame (S : {S : Finset (Fin 4) // S.card = 2}) :
      MulAction.orbitRel K4 _ (rep (cls S)) S := by
    obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp S.property
    have hS : S = ⟨{a, b}, by rw [← hSab]; exact S.property⟩ := Subtype.ext hSab
    rw [hS]
    have hsame_pair : ∀ (x y : Fin 4) (hxy : x ≠ y),
        ∃ g : Equiv.Perm (Fin 4), g ∈ K4 ∧
          g • ({x, y} : Finset (Fin 4)) = (rep (cls ⟨{x, y}, Finset.card_pair hxy⟩)).val := by
      have hrep_val : ∀ (x y : Fin 4) (hxy : x ≠ y),
          (rep (cls ⟨{x, y}, Finset.card_pair hxy⟩)).val =
            (match if ({x, y} : Finset (Fin 4)) = {0, 1} ∨ ({x, y} : Finset (Fin 4)) = {2, 3}
                then (0 : Fin 3)
              else if ({x, y} : Finset (Fin 4)) = {0, 2} ∨ ({x, y} : Finset (Fin 4)) = {1, 3}
                then 1 else 2 with
              | 0 => ({0, 1} : Finset (Fin 4))
              | 1 => {0, 2}
              | 2 => {0, 3}) := by
        intro x y hxy
        dsimp [rep, cls]
        split_ifs with h0 h1
        · rfl
        · rfl
        · rfl
      have htab : ∀ x y : Fin 4, x ≠ y →
          ∃ p ∈ [1, g₁, g₂, g₃],
            p • (match if ({x, y} : Finset (Fin 4)) = {0, 1} ∨ ({x, y} : Finset (Fin 4)) = {2, 3}
                then (0 : Fin 3)
              else if ({x, y} : Finset (Fin 4)) = {0, 2} ∨ ({x, y} : Finset (Fin 4)) = {1, 3}
                then 1 else 2 with
              | 0 => ({0, 1} : Finset (Fin 4))
              | 1 => {0, 2}
              | 2 => {0, 3}) = {x, y} := by
        decide
      intro x y hxy
      obtain ⟨p, hp, hpeq⟩ := htab x y hxy
      have hpK4 : p ∈ K4 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact K4.one_mem
        · exact hg₁
        · exact hg₂
        · exact hg₃
      exact ⟨p⁻¹, K4.inv_mem hpK4, by rw [hrep_val x y hxy, inv_smul_eq_iff]; exact hpeq.symm⟩
    obtain ⟨g, hg, heq⟩ := hsame_pair a b hab
    exact ⟨⟨g, hg⟩, Subtype.ext heq⟩
  let eqv3 : MulAction.orbitRel.Quotient K4 {S : Finset (Fin 4) // S.card = 2} ≃ Fin 3 :=
    { toFun := Quotient.lift cls fun S T ⟨g, hg⟩ ↦ by rw [← hg, hinv_K4]
      invFun := fun i ↦ Quotient.mk'' (rep i)
      left_inv := fun q ↦ Quotient.inductionOn q fun S ↦ Quotient.sound' (hsame S)
      right_inv := hcls_rep }
  rw [Nat.card_congr eqv3, Nat.card_eq_fintype_card, Fintype.card_fin]

end SharpnessWitness

end PairResolvents

end Polynomial
