/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.NicholsAlgebra.ArithmeticRootSystem

import PaperLib.RepresentationTheory.NicholsAlgebra.ClassicalChambers
import Mathlib.Tactic

/-!
# Classical Type $B$ / $B(k, l)$ and Cyclotomic $R_3$ Arithmetic Diagrams

This module proves unconditional arithmeticity
(`NicholsAlgebra.GeneralizedDynkinDiagram.IsArithmetic`) under standard Lean axioms for the four
infinite Type $B$ classical families in Heckenberger's classification table
(*Adv. Math.* **220**, 2009, Table C, Rows 3–6) over any field $K$ of characteristic zero at
arbitrary rank $m \ge 2$:

1. **Bosonic Type $B_m$** (`isArithmetic_typeB_bosonic`): $q^2 \neq 1$, $S = \emptyset$,
   $p = q^2$, $e_R = q^{-2}$, $d_R = q$.
2. **Super Type $B(k, l)$, even short root** (`isArithmetic_typeB_super_even`): $q^4 \neq 1$,
   arbitrary $S \subseteq \mathrm{Fin}(m - 1)$, $p = q^2$, $e_R = q^{-2}$, $d_R = q$.
3. **Super Type $B(k, l)$, odd short root** (`isArithmetic_typeB_super_odd`): $q^4 \neq 1$,
   arbitrary $S \subseteq \mathrm{Fin}(m - 1)$, $p = q^{-2}$, $e_R = q^2$, $d_R = -q^{-1}$.
4. **Cyclotomic $R_3$ Type $B$** (`isArithmetic_typeB_prim3`): primitive third root of unity
   $q \in K^\times$, arbitrary $S \subseteq \mathrm{Fin}(m - 1)$, $p = -q^{-1}$, $e_R = -q$,
   $d_R = q$.

All four families are realized on the ambient lattice $\mathbb{Z}^m$ via signed-permutation
Type $B$ bases inside the finite coordinate box $[-2, 2]^m$, using diagonal bicharacters for
Rows 3–5 and a signed diagonal bicharacter for Row 6, and verified via the bicharacter-lattice
arithmeticity criterion in `PaperLib.RepresentationTheory.NicholsAlgebra.ClassicalChambers`.

## Main results

* `PaperLib.NicholsAlgebra.isArithmetic_typeB_bosonic`
* `PaperLib.NicholsAlgebra.isArithmetic_typeB_super_even`
* `PaperLib.NicholsAlgebra.isArithmetic_typeB_super_odd`
* `PaperLib.NicholsAlgebra.isArithmetic_typeB_prim3`

## References

* I. Heckenberger, *The Weyl groupoid of a Nichols algebra of diagonal type*,
  Invent. Math. **164** (2006), 175–188.
* I. Heckenberger, *Classification of arithmetic root systems*,
  Adv. Math. **220** (2009), 59–124, Table C, Rows 3–6.
* Zhengtang Tan, Shouchuan Zhang, *Classification of quasi-affine Generalized Dynkin Diagrams
  with Rank 3 and Rank 2*, arXiv:2406.12867 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.NicholsAlgebra

open _root_.NicholsAlgebra _root_.NicholsAlgebra.GeneralizedDynkinDiagram

/-! ### 1. Signed-permutation Type $B$ bases and reflection closure -/

section TypeBFramework

private lemma bicharMatrix_apply {I L K : Type*} [AddCommGroup L] [Field K]
    (χ : LatticeBicharacter L Kˣ) (B : I → L) (i j : I) :
    bicharMatrix χ B i j = χ (B i) (B j) := rfl

private lemma reflectBasis_apply {I L K : Type*} [AddCommGroup L] [Field K]
    (χ : LatticeBicharacter L Kˣ) (B : I → L) (i j : I) :
    reflectBasis χ B i j =
      B j - braidedCartanInt (valMatrix (bicharMatrix χ B)) i j • B i := rfl

private lemma mutualBraiding_bicharMatrix {I L K : Type*} [AddCommGroup L] [Field K]
    (χ : LatticeBicharacter L Kˣ) (B : I → L) (i j : I) :
    mutualBraiding (bicharMatrix χ B) i j = χ (B i) (B j) * χ (B j) (B i) := rfl

private def coordBox (N : ℕ) : Set (Fin N → ℤ) :=
  Set.pi Set.univ fun _ ↦ ({-2, -1, 0, 1, 2} : Set ℤ)

private lemma coordBox_finite (N : ℕ) : (coordBox N).Finite :=
  Set.Finite.pi fun _ ↦ by simp

private lemma mem_coordBox_of_abs_le_two {N : ℕ} {v : Fin N → ℤ}
    (hv : ∀ a : Fin N, -2 ≤ v a ∧ v a ≤ 2) : v ∈ coordBox N := by
  intro a _
  have ⟨h1, h2⟩ := hv a
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

private def stdVec {N : ℕ} (a : Fin N) : Fin N → ℤ :=
  fun k ↦ if k = a then 1 else 0

@[simp]
private lemma stdVec_apply {N : ℕ} (a k : Fin N) :
    stdVec a k = if k = a then 1 else 0 := rfl

private def sgnInt (b : Bool) : ℤ :=
  if b then -1 else 1

private lemma sgnInt_not (b : Bool) : sgnInt (!b) = -sgnInt b := by
  cases b <;> rfl

private lemma sgnInt_mul_self (b : Bool) : sgnInt b * sgnInt b = 1 := by
  cases b <;> decide

private lemma sgnInt_bounds (b : Bool) : -1 ≤ sgnInt b ∧ sgnInt b ≤ 1 := by
  cases b <;> decide

private lemma neg_one_ne_one_units {K : Type*} [Field K] [CharZero K] :
    (-1 : Kˣ) ≠ 1 := by
  intro h
  have hv : (-1 : K) = 1 := congrArg Units.val h
  exact two_ne_zero (by linear_combination -hv : (2 : K) = 0)

private lemma units_sq_ne_one_of_val {K : Type*} [Field K] {q : Kˣ} (hq2 : (q : K) ^ 2 ≠ 1) :
    q ^ 2 ≠ 1 := fun h ↦
  hq2 (by simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h)

private lemma units_ne_one_of_sq_ne_one {K : Type*} [Field K] {q : Kˣ} (hq2 : q ^ 2 ≠ 1) :
    q ≠ 1 := fun h ↦ hq2 (by simp [h])

private lemma units_neg_inv_ne_one_of_sq_ne_one {K : Type*} [Field K] {q : Kˣ}
    (hq2 : q ^ 2 ≠ 1) : -q⁻¹ ≠ 1 := by
  intro h
  have hqinv : q⁻¹ = -1 := by simpa using congrArg Neg.neg h
  have hq : q = -1 := by simpa using congrArg Inv.inv hqinv
  exact hq2 (by simp [hq])

/-- Signed-permutation Type $B$ basis of `Fin m → ℤ` indexed by `π : Equiv.Perm (Fin m)` and
`τ : Fin m → Bool`. -/
private def typeBBasis {m : ℕ} (_hm : 2 ≤ m) (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool) :
    Fin m → (Fin m → ℤ) :=
  fun k ↦
    if hk : k.val + 1 < m then
      sgnInt (τ k) • stdVec (π k) - sgnInt (τ ⟨k.val + 1, hk⟩) • stdVec (π ⟨k.val + 1, hk⟩)
    else
      sgnInt (τ k) • stdVec (π k)

private lemma typeBBasis_mem_coordBox {m : ℕ} (hm : 2 ≤ m) (π : Equiv.Perm (Fin m))
    (τ : Fin m → Bool) (k : Fin m) :
    typeBBasis hm π τ k ∈ coordBox m := by
  refine mem_coordBox_of_abs_le_two fun a ↦ ?_
  simp only [typeBBasis]
  split_ifs with hk
  · have h1 := sgnInt_bounds (τ k)
    have h2 := sgnInt_bounds (τ ⟨k.val + 1, hk⟩)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdVec_apply]
    split_ifs <;> omega
  · have h1 := sgnInt_bounds (τ k)
    simp only [Pi.smul_apply, smul_eq_mul, stdVec_apply]
    split_ifs <;> omega

private lemma typeBBasis_apply_eq_zero {m : ℕ} (hm : 2 ≤ m) (π : Equiv.Perm (Fin m))
    (τ : Fin m → Bool) {j a : Fin m} (h1 : a ≠ π j)
    (h2 : ∀ hj : j.val + 1 < m, a ≠ π ⟨j.val + 1, hj⟩) :
    typeBBasis hm π τ j a = 0 := by
  simp only [typeBBasis]
  split_ifs with hj
  · simp [stdVec, h1, h2 hj]
  · simp [stdVec, h1]

private lemma dot_typeBBasis_disjoint {m : ℕ} (hm : 2 ≤ m) (π : Equiv.Perm (Fin m))
    (τ : Fin m → Bool) {i j : Fin m} (hij : i ≠ j) (h1 : j.val ≠ i.val + 1) (h2 : i.val ≠ j.val + 1)
    (a : Fin m) :
    typeBBasis hm π τ i a * typeBBasis hm π τ j a = 0 := by
  by_cases ha1 : a = π i
  · subst ha1
    rw [typeBBasis_apply_eq_zero hm π τ (j := j) (fun h ↦ hij (π.injective h))
      (fun hj h ↦ h2 (congrArg Fin.val (π.injective h))), mul_zero]
  · by_cases ha2 : ∃ hi : i.val + 1 < m, a = π ⟨i.val + 1, hi⟩
    · rcases ha2 with ⟨hi, rfl⟩
      rw [typeBBasis_apply_eq_zero hm π τ (j := j)
        (fun h ↦ h1 (congrArg Fin.val (π.injective h)).symm)
        (fun hj h ↦ Fin.val_ne_of_ne hij (by
          have := congrArg Fin.val (π.injective h); dsimp at this; omega)), mul_zero]
    · rw [typeBBasis_apply_eq_zero hm π τ (j := i) ha1 (fun hi h ↦ ha2 ⟨hi, h⟩), zero_mul]

private lemma typeBBasis_coord_mul_adj_succ {m : ℕ} (hm : 2 ≤ m) (π : Equiv.Perm (Fin m))
    (τ : Fin m → Bool) {i j : Fin m} (h1 : j.val = i.val + 1) (a : Fin m) :
    typeBBasis hm π τ i a * typeBBasis hm π τ j a = if a = π j then -1 else 0 := by
  have hi : i.val + 1 < m := by omega
  have hjeq : (⟨i.val + 1, hi⟩ : Fin m) = j := Fin.ext h1.symm
  have hne_ij : π i ≠ π j := fun h ↦ by
    have := congrArg Fin.val (π.injective h); omega
  by_cases haj : a = π j
  · subst haj
    simp only [typeBBasis, hi, ↓reduceDIte, hjeq, ↓reduceIte]
    split_ifs with hj
    · have hne_jj' : π j ≠ π ⟨j.val + 1, hj⟩ := fun h ↦ by
        have := congrArg Fin.val (π.injective h); dsimp at this; omega
      simp [stdVec, hne_ij.symm, hne_jj', sgnInt_mul_self]
    · simp [stdVec, hne_ij.symm, sgnInt_mul_self]
  · simp only [typeBBasis, hi, ↓reduceDIte, hjeq, haj, ↓reduceIte]
    split_ifs with hj
    · by_cases hai : a = π i
      · subst hai
        have hne_ij' : π i ≠ π ⟨j.val + 1, hj⟩ := fun h ↦ by
          have := congrArg Fin.val (π.injective h); dsimp at this; omega
        simp [stdVec, hne_ij, hne_ij']
      · simp [stdVec, hai, haj]
    · simp [stdVec, haj]

private lemma typeBBasis_id_injective {m : ℕ} (hm : 2 ≤ m) :
    Function.Injective (Finsupp.linearCombination ℤ (typeBBasis hm 1 (fun _ ↦ false))) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hcoord : ∀ a : Fin m,
      (∑ k : Fin m, v k * typeBBasis hm 1 (fun _ ↦ false) k a) = 0 := by
    intro a
    have ha := congrFun hv a
    simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype,
      Finset.sum_apply, smul_eq_mul] using ha
  have hzero : ∀ n : ℕ, (hn : n < m) → v ⟨n, hn⟩ = 0 := by
    intro n
    induction n with
    | zero =>
      intro hn
      have h0 := hcoord ⟨0, hn⟩
      rw [Finset.sum_eq_single ⟨0, hn⟩] at h0
      · have hlt : (0 : ℕ) + 1 < m := by omega
        simpa [typeBBasis, hlt, sgnInt, stdVec, Fin.ext_iff] using h0
      · intro k _ hk
        have hk0 : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
        simp only [typeBBasis]
        split_ifs <;> simp [sgnInt, stdVec, Fin.ext_iff, Ne.symm hk0]
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ k ih =>
      intro hkm
      have hkprev : v ⟨k, by omega⟩ = 0 := ih (by omega)
      have ha := hcoord ⟨k + 1, hkm⟩
      have hsum : ∑ j : Fin m, v j * typeBBasis hm 1 (fun _ ↦ false) j ⟨k + 1, hkm⟩ =
          v ⟨k + 1, hkm⟩ - v ⟨k, by omega⟩ := by
        have hsplit : ∀ j : Fin m,
            v j * typeBBasis hm 1 (fun _ ↦ false) j ⟨k + 1, hkm⟩ =
              (if j = ⟨k + 1, hkm⟩ then v j else 0) -
                (if j = ⟨k, by omega⟩ then v j else 0) := by
          intro j
          by_cases hj1 : j = ⟨k + 1, hkm⟩
          · subst hj1
            have hj2 : (⟨k + 1, hkm⟩ : Fin m) ≠ ⟨k, by omega⟩ := by simp [Fin.ext_iff]
            simp only [typeBBasis, hj2, ↓reduceIte]
            split_ifs
            · simp [sgnInt, stdVec, Fin.ext_iff]
            · simp [sgnInt, stdVec]
          · by_cases hj2 : j = ⟨k, by omega⟩
            · subst hj2
              simp only [typeBBasis, hj1, hkm, ↓reduceDIte, ↓reduceIte]
              simp [sgnInt, stdVec, Fin.ext_iff]
            · have h1 : k + 1 ≠ j.val := fun h ↦ hj1 (Fin.ext h.symm)
              have h2 : j.val ≠ k := fun h ↦ hj2 (Fin.ext h)
              simp only [typeBBasis, hj1, hj2, ↓reduceIte, sub_self]
              split_ifs
              · simp [sgnInt, stdVec, Fin.ext_iff, h1, Ne.symm h2]
              · simp [sgnInt, stdVec, Fin.ext_iff, h1]
        simp_rw [hsplit]
        simp [Finset.sum_sub_distrib]
      rw [hsum, hkprev, sub_zero] at ha
      exact ha
  ext k
  exact hzero k.val k.isLt

private def typeBCartanExpected (m : ℕ) (i j : Fin m) : ℤ :=
  if i.val + 1 < m then
    if j.val = i.val + 1 ∨ i.val = j.val + 1 then -1 else 0
  else
    if j.val = m - 2 then -2 else 0

private lemma typeBBasis_reflect_lt {K : Type*} [Field K] {m : ℕ} (hm : 2 ≤ m)
    (χ : LatticeBicharacter (Fin m → ℤ) Kˣ) (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool)
    {i : Fin m} (hi : i.val + 1 < m)
    (hcartan : ∀ j : Fin m, i ≠ j →
      braidedCartanInt (valMatrix (bicharMatrix χ (typeBBasis hm π τ))) i j =
        typeBCartanExpected m i j) :
    reflectBasis χ (typeBBasis hm π τ) i =
      typeBBasis hm (π * Equiv.swap i ⟨i.val + 1, hi⟩) (τ ∘ Equiv.swap i ⟨i.val + 1, hi⟩) := by
  let i' : Fin m := ⟨i.val + 1, hi⟩
  let σ : Equiv.Perm (Fin m) := Equiv.swap i i'
  funext j
  rw [reflectBasis_apply]
  by_cases hji : j = i
  · rw [hji, braidedCartanInt_self]
    simp only [typeBBasis, hi, ↓reduceDIte, Equiv.Perm.mul_apply, Function.comp_apply]
    have hsi : σ i = i' := Equiv.swap_apply_left i i'
    have hsi' : σ i' = i := Equiv.swap_apply_right i i'
    change sgnInt (τ i) • stdVec (π i) - sgnInt (τ i') • stdVec (π i') -
        (2 : ℤ) • (sgnInt (τ i) • stdVec (π i) - sgnInt (τ i') • stdVec (π i')) =
      sgnInt (τ (σ i)) • stdVec (π (σ i)) - sgnInt (τ (σ i')) • stdVec (π (σ i'))
    rw [hsi, hsi']
    funext a; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  · have hij : i ≠ j := Ne.symm hji
    rw [hcartan j hij, typeBCartanExpected, ite_eq_left hi]
    by_cases h1 : j.val = i.val + 1
    · have hji' : j = i' := Fin.ext h1
      simp only [h1, true_or, ↓reduceIte, neg_smul, one_smul, sub_neg_eq_add]
      have hsj : σ j = i := by rw [hji']; exact Equiv.swap_apply_right i i'
      by_cases hj : j.val + 1 < m
      · let j' : Fin m := ⟨j.val + 1, hj⟩
        have hj'ne1 : j' ≠ i := fun h ↦ by
          have := congrArg Fin.val h; dsimp [j'] at this; omega
        have hj'ne2 : j' ≠ i' := fun h ↦ by
          have := congrArg Fin.val h; dsimp [j', i'] at this; omega
        have hsj' : σ j' = j' := Equiv.swap_apply_of_ne_of_ne hj'ne1 hj'ne2
        simp only [typeBBasis, hi, hj, ↓reduceDIte, Equiv.Perm.mul_apply, Function.comp_apply]
        change (sgnInt (τ j) • stdVec (π j) - sgnInt (τ j') • stdVec (π j')) +
            (sgnInt (τ i) • stdVec (π i) - sgnInt (τ i') • stdVec (π i')) =
          sgnInt (τ (σ j)) • stdVec (π (σ j)) - sgnInt (τ (σ j')) • stdVec (π (σ j'))
        rw [hsj, hsj', hji']
        funext a; simp only [Pi.add_apply, Pi.sub_apply]; ring
      · simp only [typeBBasis, hi, hj, ↓reduceDIte, Equiv.Perm.mul_apply, Function.comp_apply]
        change sgnInt (τ j) • stdVec (π j) +
            (sgnInt (τ i) • stdVec (π i) - sgnInt (τ i') • stdVec (π i')) =
          sgnInt (τ (σ j)) • stdVec (π (σ j))
        rw [hsj, hji']
        funext a; simp only [Pi.add_apply, Pi.sub_apply]; ring
    · by_cases h2 : i.val = j.val + 1
      · have hj : j.val + 1 < m := by omega
        have hj'eq : (⟨j.val + 1, hj⟩ : Fin m) = i := Fin.ext h2.symm
        have hjne2 : j ≠ i' := fun h ↦ by
          have := congrArg Fin.val h; dsimp [i'] at this; omega
        have hsj : σ j = j := Equiv.swap_apply_of_ne_of_ne hji hjne2
        have hsj' : σ ⟨j.val + 1, hj⟩ = i' := by rw [hj'eq]; exact Equiv.swap_apply_left i i'
        have hcond : j.val = i.val + 1 ∨ i.val = j.val + 1 := Or.inr h2
        simp only [hcond, ↓reduceIte, neg_smul, one_smul, sub_neg_eq_add,
          typeBBasis, hi, hj, ↓reduceDIte, Equiv.Perm.mul_apply, Function.comp_apply]
        change (sgnInt (τ j) • stdVec (π j) -
              sgnInt (τ ⟨j.val + 1, hj⟩) • stdVec (π ⟨j.val + 1, hj⟩)) +
            (sgnInt (τ i) • stdVec (π i) - sgnInt (τ i') • stdVec (π i')) =
          sgnInt (τ (σ j)) • stdVec (π (σ j)) -
            sgnInt (τ (σ ⟨j.val + 1, hj⟩)) • stdVec (π (σ ⟨j.val + 1, hj⟩))
        rw [hsj, hsj', hj'eq]
        funext a; simp only [Pi.add_apply, Pi.sub_apply]; ring
      · simp only [h1, h2, or_self, ↓reduceIte, zero_smul, sub_zero]
        have hjne2 : j ≠ i' := fun h ↦ h1 (congrArg Fin.val h)
        have hsj : σ j = j := Equiv.swap_apply_of_ne_of_ne hji hjne2
        simp only [typeBBasis, Equiv.Perm.mul_apply, Function.comp_apply]
        split_ifs with hj
        · have hj'ne1 : (⟨j.val + 1, hj⟩ : Fin m) ≠ i := fun h ↦ h2 (congrArg Fin.val h).symm
          have hj'ne2 : (⟨j.val + 1, hj⟩ : Fin m) ≠ i' := fun h ↦ by
            have := congrArg Fin.val h; dsimp [i'] at this; omega
          have hsj' : σ ⟨j.val + 1, hj⟩ = ⟨j.val + 1, hj⟩ :=
            Equiv.swap_apply_of_ne_of_ne hj'ne1 hj'ne2
          change sgnInt (τ j) • stdVec (π j) -
              sgnInt (τ ⟨j.val + 1, hj⟩) • stdVec (π ⟨j.val + 1, hj⟩) =
            sgnInt (τ (σ j)) • stdVec (π (σ j)) -
              sgnInt (τ (σ ⟨j.val + 1, hj⟩)) • stdVec (π (σ ⟨j.val + 1, hj⟩))
          rw [hsj, hsj']
        · change sgnInt (τ j) • stdVec (π j) = sgnInt (τ (σ j)) • stdVec (π (σ j))
          rw [hsj]

private lemma typeBBasis_reflect_last {K : Type*} [Field K] {m : ℕ} (hm : 2 ≤ m)
    (χ : LatticeBicharacter (Fin m → ℤ) Kˣ) (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool)
    {i : Fin m} (hi : ¬ i.val + 1 < m)
    (hcartan : ∀ j : Fin m, i ≠ j →
      braidedCartanInt (valMatrix (bicharMatrix χ (typeBBasis hm π τ))) i j =
        typeBCartanExpected m i j) :
    reflectBasis χ (typeBBasis hm π τ) i =
      typeBBasis hm π (Function.update τ i (!τ i)) := by
  have hi_val : i.val = m - 1 := by omega
  funext j
  rw [reflectBasis_apply]
  by_cases hji : j = i
  · rw [hji, braidedCartanInt_self]
    simp only [typeBBasis, hi, ↓reduceDIte, Function.update_self, sgnInt_not]
    funext a
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdVec_apply]
    split_ifs <;> ring
  · have hij : i ≠ j := Ne.symm hji
    rw [hcartan j hij, typeBCartanExpected, ite_eq_right hi]
    have hj : j.val + 1 < m := by
      have : j.val ≠ i.val := Fin.val_ne_of_ne hji
      omega
    by_cases h2 : j.val = m - 2
    · rw [ite_eq_left h2]
      have hj'eq : (⟨j.val + 1, hj⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
      simp only [typeBBasis, hi, hj, ↓reduceDIte, Function.update_of_ne hji, hj'eq,
        Function.update_self, sgnInt_not]
      funext a
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · rw [ite_eq_right h2]
      have hj'ne : (⟨j.val + 1, hj⟩ : Fin m) ≠ i := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp only [zero_smul, sub_zero, typeBBasis, hj, ↓reduceDIte,
        Function.update_of_ne hji, Function.update_of_ne hj'ne]

/-- Shared Type $B$ reflection-closure criterion: any lattice bicharacter whose values on every
signed-permutation Type $B$ basis have non-`1` diagonals and the Type $B$ Cartan matrix yields an
arithmetic diagonal braiding on the standard Type $B$ basis. -/
private lemma isArithmeticBraiding_typeB {K : Type*} [Field K] {m : ℕ} (hm : 2 ≤ m)
    (χ : LatticeBicharacter (Fin m → ℤ) Kˣ)
    (hdiag : ∀ (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool) (i : Fin m),
      χ (typeBBasis hm π τ i) (typeBBasis hm π τ i) ≠ 1)
    (hcartan : ∀ (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool) (i j : Fin m), i ≠ j →
      IsAdmissibleAt (valMatrix (bicharMatrix χ (typeBBasis hm π τ))) i j ∧
        braidedCartanInt (valMatrix (bicharMatrix χ (typeBBasis hm π τ))) i j =
          typeBCartanExpected m i j) :
    IsArithmeticBraiding (bicharMatrix χ (typeBBasis hm 1 (fun _ ↦ false))) := by
  refine isArithmeticBraiding_bicharMatrix χ (coordBox m) (coordBox_finite m)
    (fun B ↦ ∃ (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool), B = typeBBasis hm π τ)
    (typeBBasis hm 1 (fun _ ↦ false)) ⟨1, fun _ ↦ false, rfl⟩
    (typeBBasis_id_injective hm) ?_ ?_ ?_ ?_
  · rintro _ ⟨π, τ, rfl⟩ i
    exact typeBBasis_mem_coordBox hm π τ i
  · rintro _ ⟨π, τ, rfl⟩ i
    exact hdiag π τ i
  · rintro _ ⟨π, τ, rfl⟩ i j
    by_cases hij : i = j
    · subst hij; exact isAdmissibleAt_self _ _
    · exact (hcartan π τ i j hij).1
  · rintro _ ⟨π, τ, rfl⟩ i
    by_cases hi : i.val + 1 < m
    · exact ⟨π * Equiv.swap i ⟨i.val + 1, hi⟩, τ ∘ Equiv.swap i ⟨i.val + 1, hi⟩,
        typeBBasis_reflect_lt hm χ π τ hi (fun j hij ↦ (hcartan π τ i j hij).2)⟩
    · exact ⟨π, Function.update τ i (!τ i),
        typeBBasis_reflect_last hm χ π τ hi (fun j hij ↦ (hcartan π τ i j hij).2)⟩

private lemma isArithmeticBraiding_typeB_of_edge {K : Type*} [Field K] {m : ℕ} (hm : 2 ≤ m)
    (χ : LatticeBicharacter (Fin m → ℤ) Kˣ) (edgeVal : Fin m → Kˣ)
    (hdiag : ∀ (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool) (i : Fin m),
      χ (typeBBasis hm π τ i) (typeBBasis hm π τ i) ≠ 1)
    (hedge_succ : ∀ (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool) (i j : Fin m),
      j.val = i.val + 1 →
        mutualBraiding (bicharMatrix χ (typeBBasis hm π τ)) i j = edgeVal (π j))
    (hedge_disj : ∀ (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool) (i j : Fin m),
      i ≠ j → j.val ≠ i.val + 1 → i.val ≠ j.val + 1 →
        mutualBraiding (bicharMatrix χ (typeBBasis hm π τ)) i j = 1)
    (hedge_ne : ∀ a : Fin m, edgeVal a ≠ 1)
    (hcartan_lt : ∀ (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool) (i : Fin m)
      (hi : i.val + 1 < m) (b : Fin m), (b = π i ∨ b = π ⟨i.val + 1, hi⟩) →
        let d := χ (typeBBasis hm π τ i) (typeBBasis hm π τ i)
        d * edgeVal b = 1 ∨ d ^ 2 = 1)
    (hcartan_last : ∀ (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool) (i : Fin m),
      ¬ i.val + 1 < m →
        let d := χ (typeBBasis hm π τ i) (typeBBasis hm π τ i)
        let e := edgeVal (π i)
        d ^ 2 ≠ 1 ∧ d * e ≠ 1 ∧ (d ^ 3 = 1 ∨ d ^ 2 * e = 1)) :
    IsArithmeticBraiding (bicharMatrix χ (typeBBasis hm 1 (fun _ ↦ false))) := by
  refine isArithmeticBraiding_typeB hm χ hdiag fun π τ i j hij ↦ ?_
  have hdi : bicharMatrix χ (typeBBasis hm π τ) i i ≠ 1 := hdiag π τ i
  by_cases hi : i.val + 1 < m
  · rw [typeBCartanExpected, ite_eq_left hi]
    by_cases h1 : j.val = i.val + 1
    · have hjeq : (⟨i.val + 1, hi⟩ : Fin m) = j := Fin.ext h1.symm
      have hedge := hedge_succ π τ i j h1
      rw [ite_eq_left (Or.inl h1)]
      rcases hcartan_lt π τ i hi (π j) (Or.inr (congrArg π hjeq.symm)) with hmul | hsq
      · exact cartan_neg_one_of_mul_eq_one hij hdi (hedge ▸ hedge_ne (π j)) (hedge ▸ hmul)
      · exact cartan_neg_one_of_sq_eq_one hij hdi (hedge ▸ hedge_ne (π j)) hsq
    · by_cases h2 : i.val = j.val + 1
      · have hedge : mutualBraiding (bicharMatrix χ (typeBBasis hm π τ)) i j = edgeVal (π i) := by
          rw [mutualBraiding_symm]; exact hedge_succ π τ j i h2
        rw [ite_eq_left (Or.inr h2)]
        rcases hcartan_lt π τ i hi (π i) (Or.inl rfl) with hmul | hsq
        · exact cartan_neg_one_of_mul_eq_one hij hdi (hedge ▸ hedge_ne (π i)) (hedge ▸ hmul)
        · exact cartan_neg_one_of_sq_eq_one hij hdi (hedge ▸ hedge_ne (π i)) hsq
      · rw [ite_eq_right (not_or.mpr ⟨h1, h2⟩)]
        exact cartan_zero_of_edge_one hij hdi (hedge_disj π τ i j hij h1 h2)
  · rw [typeBCartanExpected, ite_eq_right hi]
    have hi_val : i.val = m - 1 := by omega
    by_cases h2 : j.val = m - 2
    · rw [ite_eq_left h2]
      have hedge : mutualBraiding (bicharMatrix χ (typeBBasis hm π τ)) i j = edgeVal (π i) := by
        rw [mutualBraiding_symm]; exact hedge_succ π τ j i (by omega)
      obtain ⟨hd2, hde, h2'⟩ := hcartan_last π τ i hi
      exact cartan_neg_two_of_sq_mul_or_cube hij hdi hd2 (hedge ▸ hedge_ne (π i))
        (hedge ▸ hde) (hedge ▸ h2')
    · rw [ite_eq_right h2]
      exact cartan_zero_of_edge_one hij hdi (hedge_disj π τ i j hij (by omega) (by omega))

private lemma simpleChainGDD_vertexLabel_eq_of_lt {K : Type*} [Field K] {n : ℕ}
    {p : Kˣ} (hp : p ≠ 1) (S : Finset (Fin n)) {k : Fin n} (hk : k.val + 1 < n) :
    (simpleChainGDD n p S).vertexLabel k =
      if (k ∈ S ↔ (⟨k.val + 1, hk⟩ : Fin n) ∈ S) then
        if (⟨k.val + 1, hk⟩ : Fin n) ∈ S then p⁻¹ else p
      else -1 := by
  rw [simpleChainGDD_vertexLabel_of_lt p S hk]
  have hp_inv : p = p⁻¹ → p = -1 := by
    intro hpp
    have hmul : p * p = 1 := by simpa [eq_inv_iff_mul_eq_one] using hpp
    have hsq : (p : K) ^ 2 = 1 := by simpa [sq] using congrArg Units.val hmul
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exact absurd (Units.ext h1) hp
    · exact Units.ext hm1
  by_cases h1 : k ∈ S <;> by_cases h2 : (⟨k.val + 1, hk⟩ : Fin n) ∈ S
  · simp [h1, h2]
  · dsimp only
    simp only [h1, h2, ↓reduceIte, iff_false, not_true_eq_false]
    rw [ite_eq_left h1, ite_eq_right h2]
    by_cases hpp : p = p⁻¹
    · rw [ite_eq_left hpp, inv_inv, hp_inv hpp]
    · rw [ite_eq_right hpp]
  · dsimp only
    simp only [h1, h2, ↓reduceIte, false_iff, not_true_eq_false]
    rw [ite_eq_right h1, ite_eq_left h2]
    by_cases hpp : p⁻¹ = p
    · rw [ite_eq_left hpp, hp_inv hpp.symm, inv_neg, inv_one]
    · rw [ite_eq_right hpp]
  · simp [h1, h2]

private lemma ofBraiding_bichar_eq_of_simpleChain_attach {K : Type*} [Field K] {m : ℕ}
    (hm : 2 ≤ m) (χ : LatticeBicharacter (Fin m → ℤ) Kˣ)
    {p eR dR : Kˣ} {S : Finset (Fin (m - 1))} {D : GeneralizedDynkinDiagram (Fin m) Kˣ}
    (hv_lt : ∀ k : Fin m, (hk : k.val < m - 1) →
      D.vertexLabel k = (simpleChainGDD (m - 1) p S).vertexLabel ⟨k.val, hk⟩)
    (hv_last : D.vertexLabel ⟨m - 1, by omega⟩ = dR)
    (he_lt : ∀ i j : Fin m, (hi : i.val < m - 1) → (hj : j.val < m - 1) →
      D.edgeLabel i j = (simpleChainGDD (m - 1) p S).edgeLabel ⟨i.val, hi⟩ ⟨j.val, hj⟩)
    (he_attach : D.edgeLabel ⟨m - 2, by omega⟩ ⟨m - 1, by omega⟩ = eR)
    (he_other : ∀ i : Fin m, i.val < m - 2 → D.edgeLabel i ⟨m - 1, by omega⟩ = 1)
    (hdiag_lt : ∀ k : Fin m, (hk : k.val < m - 1) →
      χ (typeBBasis hm 1 (fun _ ↦ false) k) (typeBBasis hm 1 (fun _ ↦ false) k) =
        (simpleChainGDD (m - 1) p S).vertexLabel ⟨k.val, hk⟩)
    (hdiag_last :
      χ (typeBBasis hm 1 (fun _ ↦ false) ⟨m - 1, by omega⟩)
        (typeBBasis hm 1 (fun _ ↦ false) ⟨m - 1, by omega⟩) = dR)
    (hedge_succ : ∀ i j : Fin m, (hj : j.val < m - 1) → j.val = i.val + 1 →
      mutualBraiding (bicharMatrix χ (typeBBasis hm 1 (fun _ ↦ false))) i j =
        if (⟨j.val, hj⟩ : Fin (m - 1)) ∈ S then p else p⁻¹)
    (hedge_attach :
      mutualBraiding (bicharMatrix χ (typeBBasis hm 1 (fun _ ↦ false)))
        ⟨m - 2, by omega⟩ ⟨m - 1, by omega⟩ = eR)
    (hedge_disj : ∀ i j : Fin m, i ≠ j → j.val ≠ i.val + 1 → i.val ≠ j.val + 1 →
      mutualBraiding (bicharMatrix χ (typeBBasis hm 1 (fun _ ↦ false))) i j = 1) :
    ofBraiding (bicharMatrix χ (typeBBasis hm 1 (fun _ ↦ false))) = D := by
  refine GeneralizedDynkinDiagram.ext (funext fun k ↦ ?_) (funext₂ fun i j ↦ ?_)
  · rw [ofBraiding_vertexLabel, bicharMatrix_apply]
    by_cases hk : k.val < m - 1
    · rw [hv_lt k hk, hdiag_lt k hk]
    · have hkeq : k = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hkeq, hv_last, hdiag_last]
  · by_cases hij : i = j
    · subst hij; simp
    · rw [ofBraiding_edgeLabel_of_ne _ hij]
      by_cases hi : i.val < m - 1
      · by_cases hj : j.val < m - 1
        · rw [he_lt i j hi hj]
          by_cases h1 : j.val = i.val + 1
          · rw [simpleChainGDD_edgeLabel_succ p S h1, hedge_succ i j hj h1]
          · by_cases h2 : i.val = j.val + 1
            · rw [(simpleChainGDD (m - 1) p S).edgeLabel_symm,
                simpleChainGDD_edgeLabel_succ p S h2, mutualBraiding_symm, hedge_succ j i hi h2]
            · rw [simpleChainGDD_edgeLabel_of_not_adj p S h1 h2]
              exact hedge_disj i j hij h1 h2
        · have hjeq : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hjeq]
          by_cases hi2 : i.val < m - 2
          · rw [he_other i hi2]
            exact hedge_disj i ⟨m - 1, by omega⟩ (hjeq ▸ hij) (by dsimp; omega) (by dsimp; omega)
          · have hieq : i = ⟨m - 2, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hieq, he_attach, hedge_attach]
      · have hieq : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hj : j.val < m - 1 := by
          have : i.val ≠ j.val := Fin.val_ne_of_ne hij
          omega
        rw [hieq, D.edgeLabel_symm, mutualBraiding_symm]
        by_cases hj2 : j.val < m - 2
        · rw [he_other j hj2]
          exact hedge_disj j ⟨m - 1, by omega⟩ (Ne.symm (hieq ▸ hij))
            (by dsimp; omega) (by dsimp; omega)
        · have hjeq : j = ⟨m - 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hjeq, he_attach, hedge_attach]

end TypeBFramework

/-! ### 2. Diagonal bicharacter for Type $B_m$ and $B(k, l)$ -/

section DiagBichar

private def diagBichar {K : Type*} [CommRing K] {N : ℕ} (u : Fin N → Kˣ) :
    LatticeBicharacter (Fin N → ℤ) Kˣ where
  toFun x y := ∏ a : Fin N, u a ^ (x a * y a)
  map_add_left' x y z := by
    simp only [Pi.add_apply, add_mul, zpow_add, Finset.prod_mul_distrib]
  map_add_right' x y z := by
    simp only [Pi.add_apply, mul_add, zpow_add, Finset.prod_mul_distrib]

private lemma diagBichar_symm {K : Type*} [CommRing K] {N : ℕ} (u : Fin N → Kˣ)
    (x y : Fin N → ℤ) : diagBichar u x y = diagBichar u y x := by
  simp only [diagBichar, mul_comm]

private lemma diagBichar_eq_one_of_disjoint {K : Type*} [CommRing K] {N : ℕ} (u : Fin N → Kˣ)
    {x y : Fin N → ℤ} (h : ∀ a : Fin N, x a * y a = 0) :
    diagBichar u x y = 1 := by
  change ∏ a : Fin N, u a ^ (x a * y a) = 1
  simp [h]

private lemma diagBichar_single_self {K : Type*} [CommRing K] {N : ℕ} (u : Fin N → Kˣ)
    (a : Fin N) (sa : Bool) :
    diagBichar u (sgnInt sa • stdVec a) (sgnInt sa • stdVec a) = u a := by
  change ∏ c : Fin N, u c ^ ((sgnInt sa • stdVec a) c * (sgnInt sa • stdVec a) c) = u a
  rw [Finset.prod_eq_single a]
  · simp [sgnInt_mul_self]
  · intro c _ hca; simp [stdVec, hca]
  · intro h; exact absurd (Finset.mem_univ a) h

private lemma diagBichar_diff_self {K : Type*} [CommRing K] {N : ℕ} (u : Fin N → Kˣ)
    {a b : Fin N} (hab : a ≠ b) (sa sb : Bool) :
    diagBichar u (sgnInt sa • stdVec a - sgnInt sb • stdVec b)
      (sgnInt sa • stdVec a - sgnInt sb • stdVec b) = u a * u b := by
  let x := sgnInt sa • stdVec a - sgnInt sb • stdVec b
  change ∏ c : Fin N, u c ^ (x c * x c) = u a * u b
  rw [← Finset.prod_subset (s₁ := {a, b}) (Finset.subset_univ _)]
  · rw [Finset.prod_pair hab]
    have hxa : x a = sgnInt sa := by simp [x, stdVec, hab]
    have hxb : x b = -sgnInt sb := by simp [x, stdVec, hab.symm]
    rw [hxa, hxb, sgnInt_mul_self, neg_mul_neg, sgnInt_mul_self, zpow_one, zpow_one]
  · intro c _ hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    have hxc : x c = 0 := by simp [x, stdVec, hc.1, hc.2]
    simp [hxc]

private def typeBUnit {K : Type*} [CommRing K] {N : ℕ} (q : Kˣ) (s : Fin N → Bool)
    (a : Fin N) : Kˣ :=
  if s a then -q⁻¹ else q

private lemma typeBUnit_inv_sq {K : Type*} [CommRing K] {N : ℕ} (q : Kˣ) (s : Fin N → Bool)
    (a : Fin N) :
    (typeBUnit q s a)⁻¹ * (typeBUnit q s a)⁻¹ = if s a then q ^ 2 else q⁻¹ ^ 2 := by
  cases ha : s a <;> simp [typeBUnit, ha, sq]

private lemma typeBUnit_mul_values {K : Type*} [CommRing K] {N : ℕ} (q : Kˣ) (s : Fin N → Bool)
    (a b : Fin N) :
    (s a = false ∧ s b = false → typeBUnit q s a * typeBUnit q s b = q ^ 2) ∧
    (s a = true ∧ s b = true → typeBUnit q s a * typeBUnit q s b = q⁻¹ ^ 2) ∧
    (s a ≠ s b → typeBUnit q s a * typeBUnit q s b = -1) := by
  refine ⟨fun ⟨ha, hb⟩ ↦ by simp [typeBUnit, ha, hb, sq],
    fun ⟨ha, hb⟩ ↦ by simp [typeBUnit, ha, hb, sq], fun hab ↦ ?_⟩
  cases ha : s a <;> cases hb : s b <;> simp_all [typeBUnit]

private lemma typeBUnit_mul_or_sq {K : Type*} [CommRing K] {N : ℕ} (q : Kˣ) (s : Fin N → Bool)
    (a b : Fin N) :
    (typeBUnit q s a * typeBUnit q s b) * ((typeBUnit q s a)⁻¹ * (typeBUnit q s a)⁻¹) = 1 ∨
      (typeBUnit q s a * typeBUnit q s b) ^ 2 = 1 := by
  cases ha : s a <;> cases hb : s b
  · left; simp [typeBUnit, ha, hb]
  · right; simp [typeBUnit, ha, hb]
  · right; simp [typeBUnit, ha, hb]
  · left; simp [typeBUnit, ha, hb]

private lemma typeBBasis_diag_of_diagBichar {K : Type*} [CommRing K] {m : ℕ} (hm : 2 ≤ m)
    (u : Fin m → Kˣ) (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool) (k : Fin m) :
    diagBichar u (typeBBasis hm π τ k) (typeBBasis hm π τ k) =
      if hk : k.val + 1 < m then u (π k) * u (π ⟨k.val + 1, hk⟩) else u (π k) := by
  simp only [typeBBasis]
  split_ifs with hk
  · have hne : π k ≠ π ⟨k.val + 1, hk⟩ := fun h ↦ by
      have := congrArg Fin.val (π.injective h); dsimp at this; omega
    exact diagBichar_diff_self u hne (τ k) (τ ⟨k.val + 1, hk⟩)
  · exact diagBichar_single_self u (π k) (τ k)

private lemma typeBBasis_adj_succ_diag {K : Type*} [CommRing K] {m : ℕ} (hm : 2 ≤ m)
    (u : Fin m → Kˣ) (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool)
    {i j : Fin m} (h1 : j.val = i.val + 1) :
    diagBichar u (typeBBasis hm π τ i) (typeBBasis hm π τ j) = (u (π j))⁻¹ := by
  change ∏ a : Fin m, u a ^ (typeBBasis hm π τ i a * typeBBasis hm π τ j a) = (u (π j))⁻¹
  rw [Finset.prod_eq_single (π j)]
  · rw [typeBBasis_coord_mul_adj_succ hm π τ h1, ite_eq_left rfl, zpow_neg_one]
  · intro a _ haj
    rw [typeBBasis_coord_mul_adj_succ hm π τ h1, ite_eq_right haj, zpow_zero]
  · intro h; exact absurd (Finset.mem_univ (π j)) h

private lemma typeBBasis_mutual_adj_succ_diag {K : Type*} [Field K] {m : ℕ} (hm : 2 ≤ m)
    (u : Fin m → Kˣ) (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool)
    {i j : Fin m} (h1 : j.val = i.val + 1) :
    mutualBraiding (bicharMatrix (diagBichar u) (typeBBasis hm π τ)) i j =
      (u (π j))⁻¹ * (u (π j))⁻¹ := by
  rw [mutualBraiding_bicharMatrix, diagBichar_symm u (typeBBasis hm π τ j),
    typeBBasis_adj_succ_diag hm u π τ h1]

private lemma typeBBasis_mutual_disjoint_diag {K : Type*} [Field K] {m : ℕ} (hm : 2 ≤ m)
    (u : Fin m → Kˣ) (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool)
    {i j : Fin m} (hij : i ≠ j) (h1 : j.val ≠ i.val + 1) (h2 : i.val ≠ j.val + 1) :
    mutualBraiding (bicharMatrix (diagBichar u) (typeBBasis hm π τ)) i j = 1 := by
  rw [mutualBraiding_bicharMatrix, diagBichar_symm u (typeBBasis hm π τ j),
    diagBichar_eq_one_of_disjoint u (dot_typeBBasis_disjoint hm π τ hij h1 h2), one_mul]

private lemma isArithmeticBraiding_typeB_diag {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm : 2 ≤ m) {q : Kˣ} (hq2 : (q : K) ^ 2 ≠ 1) (s : Fin m → Bool) :
    IsArithmeticBraiding
      (bicharMatrix (diagBichar (typeBUnit q s)) (typeBBasis hm 1 (fun _ ↦ false))) := by
  have hq2u : q ^ 2 ≠ 1 := units_sq_ne_one_of_val hq2
  have hq2inv : q⁻¹ ^ 2 ≠ 1 := fun h ↦
    hq2u (inv_eq_one.mp (by simpa [inv_pow] using h : (q ^ 2)⁻¹ = 1))
  have hq1 : q ≠ 1 := units_ne_one_of_sq_ne_one hq2u
  have hqneg : -q⁻¹ ≠ 1 := units_neg_inv_ne_one_of_sq_ne_one hq2u
  have hu_ne : ∀ a : Fin m, typeBUnit q s a ≠ 1 := fun a ↦ by
    cases ha : s a <;> simp [typeBUnit, ha, hq1, hqneg]
  have hu_sq_ne : ∀ a : Fin m, typeBUnit q s a ^ 2 ≠ 1 := fun a ↦ by
    cases ha : s a <;> simp [typeBUnit, ha, hq2u]
  have hu_inv_sq_ne : ∀ a : Fin m, (typeBUnit q s a)⁻¹ * (typeBUnit q s a)⁻¹ ≠ 1 := fun a ↦ by
    rw [typeBUnit_inv_sq]; cases s a <;> simp [hq2u]
  have hdiag : ∀ (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool) (i : Fin m),
      diagBichar (typeBUnit q s) (typeBBasis hm π τ i) (typeBBasis hm π τ i) ≠ 1 := by
    intro π τ i
    rw [typeBBasis_diag_of_diagBichar]
    split_ifs with hi
    · have hvals := typeBUnit_mul_values q s (π i) (π ⟨i.val + 1, hi⟩)
      cases ha : s (π i) <;> cases hb : s (π ⟨i.val + 1, hi⟩)
      · rw [hvals.1 ⟨ha, hb⟩]; exact hq2u
      · rw [hvals.2.2 (by simp [ha, hb])]; exact neg_one_ne_one_units
      · rw [hvals.2.2 (by simp [ha, hb])]; exact neg_one_ne_one_units
      · rw [hvals.2.1 ⟨ha, hb⟩]; exact hq2inv
    · exact hu_ne (π i)
  refine isArithmeticBraiding_typeB_of_edge hm (diagBichar (typeBUnit q s))
    (fun a ↦ (typeBUnit q s a)⁻¹ * (typeBUnit q s a)⁻¹) hdiag
    (fun π τ i j h1 ↦ typeBBasis_mutual_adj_succ_diag hm (typeBUnit q s) π τ h1)
    (fun π τ i j hij h1 h2 ↦ typeBBasis_mutual_disjoint_diag hm (typeBUnit q s) π τ hij h1 h2)
    hu_inv_sq_ne ?_ ?_
  · intro π τ i hi b hb
    dsimp only
    rw [typeBBasis_diag_of_diagBichar, dite_eq_left hi]
    rcases hb with rfl | rfl
    · exact typeBUnit_mul_or_sq q s (π i) (π ⟨i.val + 1, hi⟩)
    · rw [mul_comm (typeBUnit q s (π i))]
      exact typeBUnit_mul_or_sq q s (π ⟨i.val + 1, hi⟩) (π i)
  · intro π τ i hi
    dsimp only
    rw [typeBBasis_diag_of_diagBichar, dite_eq_right hi]
    refine ⟨hu_sq_ne (π i), ?_, Or.inr (Units.ext (by simp [sq, mul_assoc]))⟩
    have hsimpl : typeBUnit q s (π i) * ((typeBUnit q s (π i))⁻¹ * (typeBUnit q s (π i))⁻¹) =
        (typeBUnit q s (π i))⁻¹ := by rw [← mul_assoc, mul_inv_cancel, one_mul]
    rw [hsimpl]
    exact inv_ne_one.mpr (hu_ne (π i))

private lemma isArithmetic_typeB_even_aux {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : 2 ≤ m)
    {q : Kˣ} (hq2 : (q : K) ^ 2 ≠ 1) (S : Finset (Fin (m - 1)))
    (D : GeneralizedDynkinDiagram (Fin m) Kˣ)
    (hv_lt : ∀ k : Fin m, (hk : k.val < m - 1) →
      D.vertexLabel k = (simpleChainGDD (m - 1) (q ^ 2) S).vertexLabel ⟨k.val, hk⟩)
    (hv_last : D.vertexLabel ⟨m - 1, by omega⟩ = q)
    (he_lt : ∀ i j : Fin m, (hi : i.val < m - 1) → (hj : j.val < m - 1) →
      D.edgeLabel i j = (simpleChainGDD (m - 1) (q ^ 2) S).edgeLabel ⟨i.val, hi⟩ ⟨j.val, hj⟩)
    (he_attach : D.edgeLabel ⟨m - 2, by omega⟩ ⟨m - 1, by omega⟩ = q⁻¹ ^ 2)
    (he_other : ∀ i : Fin m, i.val < m - 2 → D.edgeLabel i ⟨m - 1, by omega⟩ = 1) :
    D.IsArithmetic := by
  have hq2u : q ^ 2 ≠ 1 := units_sq_ne_one_of_val hq2
  let s : Fin m → Bool := fun a ↦
    if ha : a.val < m - 1 then decide ((⟨a.val, ha⟩ : Fin (m - 1)) ∈ S) else false
  have harith := isArithmeticBraiding_typeB_diag hm hq2 s
  have hmatch :
      ofBraiding (bicharMatrix (diagBichar (typeBUnit q s)) (typeBBasis hm 1 (fun _ ↦ false))) =
        D := by
    refine ofBraiding_bichar_eq_of_simpleChain_attach hm (diagBichar (typeBUnit q s))
      hv_lt hv_last he_lt he_attach he_other ?_ ?_ ?_ ?_ ?_
    · intro k hk
      have hk1 : k.val + 1 < m := by omega
      rw [typeBBasis_diag_of_diagBichar, dite_eq_left hk1,
        Equiv.Perm.one_apply, Equiv.Perm.one_apply]
      have hvals := typeBUnit_mul_values q s k ⟨k.val + 1, hk1⟩
      have hs1 : s k = decide ((⟨k.val, hk⟩ : Fin (m - 1)) ∈ S) := by simp [s, hk]
      by_cases hkn : k.val + 1 < m - 1
      · rw [simpleChainGDD_vertexLabel_eq_of_lt hq2u S hkn]
        have hs2 : s ⟨k.val + 1, hk1⟩ = decide ((⟨k.val + 1, hkn⟩ : Fin (m - 1)) ∈ S) := by
          simp [s, hkn]
        by_cases h1 : (⟨k.val, hk⟩ : Fin (m - 1)) ∈ S <;>
          by_cases h2 : (⟨k.val + 1, hkn⟩ : Fin (m - 1)) ∈ S
        · rw [hvals.2.1 ⟨by simpa [h1] using hs1, by simpa [h2] using hs2⟩]
          simp [h1, h2, inv_pow]
        · rw [hvals.2.2 (by simp [hs1, hs2, h1, h2])]; simp [h1, h2]
        · rw [hvals.2.2 (by simp [hs1, hs2, h1, h2])]; simp [h1, h2]
        · rw [hvals.1 ⟨by simpa [h1] using hs1, by simpa [h2] using hs2⟩]; simp [h1, h2]
      · rw [simpleChainGDD_vertexLabel_of_not_lt (q ^ 2) S hkn]
        have hs2 : s ⟨k.val + 1, hk1⟩ = false := by simp [s, hkn]
        by_cases h1 : (⟨k.val, hk⟩ : Fin (m - 1)) ∈ S
        · rw [hvals.2.2 (by simp [hs1, hs2, h1])]; simp [h1]
        · rw [hvals.1 ⟨by simpa [h1] using hs1, hs2⟩]; simp [h1]
    · rw [typeBBasis_diag_of_diagBichar, dite_eq_right (by dsimp; omega), Equiv.Perm.one_apply]
      simp [typeBUnit, s]
    · intro i j hj h1
      rw [typeBBasis_mutual_adj_succ_diag hm (typeBUnit q s) 1 (fun _ ↦ false) h1,
        Equiv.Perm.one_apply, typeBUnit_inv_sq]
      have hsj : s j = decide ((⟨j.val, hj⟩ : Fin (m - 1)) ∈ S) := by simp [s, hj]
      rw [hsj]
      by_cases hjS : (⟨j.val, hj⟩ : Fin (m - 1)) ∈ S <;> simp [hjS, inv_pow]
    · rw [typeBBasis_mutual_adj_succ_diag hm (typeBUnit q s) 1 (fun _ ↦ false) (by dsimp; omega),
        Equiv.Perm.one_apply, typeBUnit_inv_sq]
      simp [s]
    · intro i j hij h1 h2
      exact typeBBasis_mutual_disjoint_diag hm (typeBUnit q s) 1 (fun _ ↦ false) hij h1 h2
  exact hmatch ▸ (isArithmetic_ofBraiding_iff _).mpr harith

/-- Arithmeticity of bosonic Type $B_m$ generalized Dynkin diagrams
(Heckenberger, *Adv. Math.* **220**, 2009, Table C, Row 3) under standard Lean axioms. -/
theorem isArithmetic_typeB_bosonic {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : 2 ≤ m)
    {q : Kˣ} (hq2 : (q : K) ^ 2 ≠ 1) (D : GeneralizedDynkinDiagram (Fin m) Kˣ)
    (hv_lt : ∀ k : Fin m, (hk : k.val < m - 1) →
      D.vertexLabel k = (simpleChainGDD (m - 1) (q ^ 2) ∅).vertexLabel ⟨k.val, hk⟩)
    (hv_last : D.vertexLabel ⟨m - 1, by omega⟩ = q)
    (he_lt : ∀ i j : Fin m, (hi : i.val < m - 1) → (hj : j.val < m - 1) →
      D.edgeLabel i j = (simpleChainGDD (m - 1) (q ^ 2) ∅).edgeLabel ⟨i.val, hi⟩ ⟨j.val, hj⟩)
    (he_attach : D.edgeLabel ⟨m - 2, by omega⟩ ⟨m - 1, by omega⟩ = q⁻¹ ^ 2)
    (he_other : ∀ i : Fin m, i.val < m - 2 → D.edgeLabel i ⟨m - 1, by omega⟩ = 1) :
    D.IsArithmetic :=
  isArithmetic_typeB_even_aux hm hq2 ∅ D hv_lt hv_last he_lt he_attach he_other

/-- Arithmeticity of orthosymplectic super Type $B(k, l)$ diagrams with even short root
(Heckenberger, *Adv. Math.* **220**, 2009, Table C, Row 4) under standard Lean axioms. -/
theorem isArithmetic_typeB_super_even {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : 2 ≤ m)
    {q : Kˣ} (hq4 : (q : K) ^ 4 ≠ 1) (S : Finset (Fin (m - 1)))
    (D : GeneralizedDynkinDiagram (Fin m) Kˣ)
    (hv_lt : ∀ k : Fin m, (hk : k.val < m - 1) →
      D.vertexLabel k = (simpleChainGDD (m - 1) (q ^ 2) S).vertexLabel ⟨k.val, hk⟩)
    (hv_last : D.vertexLabel ⟨m - 1, by omega⟩ = q)
    (he_lt : ∀ i j : Fin m, (hi : i.val < m - 1) → (hj : j.val < m - 1) →
      D.edgeLabel i j = (simpleChainGDD (m - 1) (q ^ 2) S).edgeLabel ⟨i.val, hi⟩ ⟨j.val, hj⟩)
    (he_attach : D.edgeLabel ⟨m - 2, by omega⟩ ⟨m - 1, by omega⟩ = q⁻¹ ^ 2)
    (he_other : ∀ i : Fin m, i.val < m - 2 → D.edgeLabel i ⟨m - 1, by omega⟩ = 1) :
    D.IsArithmetic :=
  isArithmetic_typeB_even_aux hm
    (fun h ↦ hq4 (by linear_combination ((q : K) ^ 2 + 1) * h))
    S D hv_lt hv_last he_lt he_attach he_other

/-- Arithmeticity of orthosymplectic super Type $B(k, l)$ diagrams with odd short root
(Heckenberger, *Adv. Math.* **220**, 2009, Table C, Row 5) under standard Lean axioms. -/
theorem isArithmetic_typeB_super_odd {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : 2 ≤ m)
    {q : Kˣ} (hq4 : (q : K) ^ 4 ≠ 1) (S : Finset (Fin (m - 1)))
    (D : GeneralizedDynkinDiagram (Fin m) Kˣ)
    (hv_lt : ∀ k : Fin m, (hk : k.val < m - 1) →
      D.vertexLabel k = (simpleChainGDD (m - 1) (q⁻¹ ^ 2) S).vertexLabel ⟨k.val, hk⟩)
    (hv_last : D.vertexLabel ⟨m - 1, by omega⟩ = -q⁻¹)
    (he_lt : ∀ i j : Fin m, (hi : i.val < m - 1) → (hj : j.val < m - 1) →
      D.edgeLabel i j = (simpleChainGDD (m - 1) (q⁻¹ ^ 2) S).edgeLabel ⟨i.val, hi⟩ ⟨j.val, hj⟩)
    (he_attach : D.edgeLabel ⟨m - 2, by omega⟩ ⟨m - 1, by omega⟩ = q ^ 2)
    (he_other : ∀ i : Fin m, i.val < m - 2 → D.edgeLabel i ⟨m - 1, by omega⟩ = 1) :
    D.IsArithmetic := by
  have hq2 : (q : K) ^ 2 ≠ 1 := fun h ↦ hq4 (by linear_combination ((q : K) ^ 2 + 1) * h)
  have hq'2 : ((-q⁻¹ : Kˣ) : K) ^ 2 ≠ 1 := by
    intro h
    apply hq2
    have hval : ((q : K) ^ 2)⁻¹ = 1 := by simpa [inv_pow] using h
    exact inv_eq_one.mp hval
  have hp : (-q⁻¹ : Kˣ) ^ 2 = q⁻¹ ^ 2 := by simp
  have heR : (-q⁻¹ : Kˣ)⁻¹ ^ 2 = q ^ 2 := by simp
  exact isArithmetic_typeB_even_aux hm (q := -q⁻¹) hq'2 S D
    (by simpa [hp] using hv_lt) hv_last (by simpa [hp] using he_lt)
    (by simpa [heR] using he_attach) he_other

end DiagBichar

/-! ### 3. Signed diagonal bicharacter for cyclotomic $R_3$ Type $B$ -/

section SignedDiagBichar

private def upperSum {N : ℕ} (x y : Fin N → ℤ) : ℤ :=
  ∑ a : Fin N, ∑ b : Fin N, if a < b then x a * y b else 0

private lemma upperSum_add_left {N : ℕ} (x y z : Fin N → ℤ) :
    upperSum (x + y) z = upperSum x z + upperSum y z := by
  simp only [upperSum, Pi.add_apply, add_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs <;> simp

private lemma upperSum_add_right {N : ℕ} (x y z : Fin N → ℤ) :
    upperSum x (y + z) = upperSum x y + upperSum x z := by
  simp only [upperSum, Pi.add_apply, mul_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs <;> simp

private lemma upperSum_add_symm {N : ℕ} (x y : Fin N → ℤ) :
    upperSum x y + upperSum y x = (∑ a : Fin N, x a) * (∑ b : Fin N, y b) -
      ∑ a : Fin N, x a * y a := by
  have hswap : upperSum y x = ∑ a : Fin N, ∑ b : Fin N, if b < a then x a * y b else 0 := by
    unfold upperSum
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> ring
  have hdiag : (∑ a : Fin N, x a * y a) =
      ∑ a : Fin N, ∑ b : Fin N, if a = b then x a * y b else 0 :=
    Finset.sum_congr rfl fun a _ ↦ by simp
  have hprod : (∑ a : Fin N, x a) * (∑ b : Fin N, y b) =
      ∑ a : Fin N, ∑ b : Fin N, x a * y b := Finset.sum_mul_sum _ _ _ _
  have hsplit : ∑ a : Fin N, ∑ b : Fin N, x a * y b =
      upperSum x y + upperSum y x + ∑ a : Fin N, x a * y a := by
    rw [hswap, hdiag]
    unfold upperSum
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rcases lt_trichotomy a b with hlt | heq | hgt
    · simp [hlt, not_lt_of_gt hlt, ne_of_lt hlt]
    · subst heq; simp
    · simp [hgt, not_lt_of_gt hgt, ne_of_gt hgt]
  linarith

private lemma neg_one_zpow_even {K : Type*} [CommRing K] {k : ℤ} (hk : Even k) :
    (-1 : Kˣ) ^ k = 1 := by
  rcases hk with ⟨r, rfl⟩
  rw [← two_mul, zpow_mul]
  have h2 : (-1 : Kˣ) ^ (2 : ℤ) = 1 := by simp
  rw [h2, one_zpow]

private lemma neg_one_zpow_neg {K : Type*} [CommRing K] (k : ℤ) :
    (-1 : Kˣ) ^ (-k) = (-1 : Kˣ) ^ k := by
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

private def signedDiagBichar {K : Type*} [CommRing K] {N : ℕ} (u : Fin N → Kˣ) :
    LatticeBicharacter (Fin N → ℤ) Kˣ where
  toFun x y := (∏ a : Fin N, u a ^ (x a * y a)) * (-1 : Kˣ) ^ upperSum x y
  map_add_left' x y z := by
    simp only [Pi.add_apply, add_mul, zpow_add, Finset.prod_mul_distrib, upperSum_add_left]
    exact Units.ext (by simp only [Units.val_mul]; ring)
  map_add_right' x y z := by
    simp only [Pi.add_apply, mul_add, zpow_add, Finset.prod_mul_distrib, upperSum_add_right]
    exact Units.ext (by simp only [Units.val_mul]; ring)

private lemma signedDiagBichar_single_self {K : Type*} [CommRing K] {N : ℕ} (u : Fin N → Kˣ)
    (a : Fin N) (sa : Bool) :
    signedDiagBichar u (sgnInt sa • stdVec a) (sgnInt sa • stdVec a) = u a := by
  let x := sgnInt sa • stdVec a
  have hprod : (∏ c : Fin N, u c ^ (x c * x c)) = u a := diagBichar_single_self u a sa
  have hup : upperSum x x = 0 := by
    unfold upperSum
    refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
    split_ifs with hcd
    · by_cases hca : c = a
      · subst hca; simp [x, stdVec, ne_of_gt hcd]
      · simp [x, stdVec, hca]
    · rfl
  change (∏ c : Fin N, u c ^ (x c * x c)) * (-1 : Kˣ) ^ upperSum x x = u a
  rw [hprod, hup, zpow_zero, mul_one]

private lemma signedDiagBichar_diff_self {K : Type*} [CommRing K] {N : ℕ} (u : Fin N → Kˣ)
    {a b : Fin N} (hab : a ≠ b) (sa sb : Bool) :
    signedDiagBichar u (sgnInt sa • stdVec a - sgnInt sb • stdVec b)
      (sgnInt sa • stdVec a - sgnInt sb • stdVec b) = -(u a * u b) := by
  let x := sgnInt sa • stdVec a - sgnInt sb • stdVec b
  have hprod : (∏ c : Fin N, u c ^ (x c * x c)) = u a * u b :=
    diagBichar_diff_self u hab sa sb
  have hxa : x a = sgnInt sa := by simp [x, stdVec, hab]
  have hxb : x b = -sgnInt sb := by simp [x, stdVec, hab.symm]
  have hxc : ∀ c : Fin N, c ≠ a → c ≠ b → x c = 0 := fun c h1 h2 ↦ by
    simp [x, stdVec, h1, h2]
  have hup : upperSum x x = -(sgnInt sa * sgnInt sb) := by
    have h2 : upperSum x x + upperSum x x =
        (∑ c : Fin N, x c) * (∑ c : Fin N, x c) - ∑ c : Fin N, x c * x c :=
      upperSum_add_symm x x
    have hsum1 : (∑ c : Fin N, x c) = sgnInt sa - sgnInt sb := by
      rw [← Finset.sum_subset (s₁ := {a, b}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hab, hxa, hxb, sub_eq_add_neg]
      · intro c _ hc
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        exact hxc c hc.1 hc.2
    have hsum2 : (∑ c : Fin N, x c * x c) = 2 := by
      rw [← Finset.sum_subset (s₁ := {a, b}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hab, hxa, hxb, sgnInt_mul_self, neg_mul_neg, sgnInt_mul_self]
        rfl
      · intro c _ hc
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        simp [hxc c hc.1 hc.2]
    have hsq1 := sgnInt_mul_self sa
    have hsq2 := sgnInt_mul_self sb
    rw [hsum1, hsum2] at h2
    linarith
  have hsign : (-1 : Kˣ) ^ (-(sgnInt sa * sgnInt sb)) = -1 := by
    cases sa <;> cases sb <;> simp [sgnInt]
  change (∏ c : Fin N, u c ^ (x c * x c)) * (-1 : Kˣ) ^ upperSum x x = -(u a * u b)
  rw [hprod, hup, hsign, mul_neg, mul_one]

private lemma signedDiagBichar_mutual_of_even {K : Type*} [CommRing K] {N : ℕ} (u : Fin N → Kˣ)
    {x y : Fin N → ℤ} (heven : Even (∑ a : Fin N, x a) ∨ Even (∑ b : Fin N, y b)) :
    signedDiagBichar u x y * signedDiagBichar u y x =
      (diagBichar u x y * diagBichar u x y) * (-1 : Kˣ) ^ (∑ a : Fin N, x a * y a) := by
  change ((∏ a : Fin N, u a ^ (x a * y a)) * (-1 : Kˣ) ^ upperSum x y) *
      ((∏ a : Fin N, u a ^ (y a * x a)) * (-1 : Kˣ) ^ upperSum y x) =
    (diagBichar u x y * diagBichar u x y) * (-1 : Kˣ) ^ (∑ a : Fin N, x a * y a)
  have hprod_symm : (∏ a : Fin N, u a ^ (y a * x a)) = diagBichar u x y := by
    simpa [diagBichar] using diagBichar_symm u y x
  have hprod_eq : (∏ a : Fin N, u a ^ (x a * y a)) = diagBichar u x y := rfl
  rw [hprod_eq, hprod_symm]
  have hrearr : (diagBichar u x y * (-1 : Kˣ) ^ upperSum x y) *
      (diagBichar u x y * (-1 : Kˣ) ^ upperSum y x) =
      (diagBichar u x y * diagBichar u x y) *
        (-1 : Kˣ) ^ (upperSum x y + upperSum y x) := by
    rw [zpow_add]
    exact Units.ext (by simp only [Units.val_mul]; ring)
  rw [hrearr, upperSum_add_symm]
  have hprod_even : Even ((∑ a : Fin N, x a) * (∑ b : Fin N, y b)) := by
    rcases heven with hx | hy
    · exact hx.mul_right _
    · exact hy.mul_left _
  rw [sub_eq_add_neg, zpow_add, neg_one_zpow_even hprod_even, one_mul, neg_one_zpow_neg]

private lemma sum_typeBBasis_lt_even {m : ℕ} (hm : 2 ≤ m) (π : Equiv.Perm (Fin m))
    (τ : Fin m → Bool) {i : Fin m} (hi : i.val + 1 < m) :
    Even (∑ a : Fin m, typeBBasis hm π τ i a) := by
  have hsum : (∑ a : Fin m, typeBBasis hm π τ i a) =
      sgnInt (τ i) - sgnInt (τ ⟨i.val + 1, hi⟩) := by
    simp only [typeBBasis, hi, ↓reduceDIte, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      stdVec_apply, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  rw [hsum]
  cases τ i <;> cases τ ⟨i.val + 1, hi⟩ <;> simp [sgnInt]

private lemma typeBBasis_mutual_adj_succ_signed {K : Type*} [Field K] {m : ℕ} (hm : 2 ≤ m)
    (u : Fin m → Kˣ) (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool)
    {i j : Fin m} (h1 : j.val = i.val + 1) :
    mutualBraiding (bicharMatrix (signedDiagBichar u) (typeBBasis hm π τ)) i j =
      -((u (π j))⁻¹ * (u (π j))⁻¹) := by
  have hi : i.val + 1 < m := by omega
  have hdot : (∑ a : Fin m, typeBBasis hm π τ i a * typeBBasis hm π τ j a) = -1 := by
    simp [typeBBasis_coord_mul_adj_succ hm π τ h1]
  rw [mutualBraiding_bicharMatrix,
    signedDiagBichar_mutual_of_even u (Or.inl (sum_typeBBasis_lt_even hm π τ hi)),
    typeBBasis_adj_succ_diag hm u π τ h1, hdot, zpow_neg_one, inv_neg, inv_one, mul_neg, mul_one]

private lemma typeBBasis_mutual_disjoint_signed {K : Type*} [Field K] {m : ℕ} (hm : 2 ≤ m)
    (u : Fin m → Kˣ) (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool)
    {i j : Fin m} (hij : i ≠ j) (h1 : j.val ≠ i.val + 1) (h2 : i.val ≠ j.val + 1) :
    mutualBraiding (bicharMatrix (signedDiagBichar u) (typeBBasis hm π τ)) i j = 1 := by
  have heven : Even (∑ a : Fin m, typeBBasis hm π τ i a) ∨
      Even (∑ a : Fin m, typeBBasis hm π τ j a) := by
    by_cases hi : i.val + 1 < m
    · exact Or.inl (sum_typeBBasis_lt_even hm π τ hi)
    · have hj : j.val + 1 < m := by
        have : i.val ≠ j.val := Fin.val_ne_of_ne hij
        omega
      exact Or.inr (sum_typeBBasis_lt_even hm π τ hj)
  rw [mutualBraiding_bicharMatrix, signedDiagBichar_mutual_of_even u heven]
  have hdisj := dot_typeBBasis_disjoint hm π τ hij h1 h2
  have hsum : (∑ a : Fin m, typeBBasis hm π τ i a * typeBBasis hm π τ j a) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ hdisj a
  rw [diagBichar_eq_one_of_disjoint u hdisj, hsum, zpow_zero, one_mul, one_mul]

private def prim3Unit {K : Type*} [CommRing K] {N : ℕ} (q : Kˣ) (s : Fin N → Bool)
    (a : Fin N) : Kˣ :=
  if s a then q⁻¹ else q

private lemma prim3_facts {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq : IsPrimitiveRoot (q : K) 3) :
    q ^ 3 = 1 ∧ q ≠ 1 ∧ q ^ 2 ≠ 1 ∧ q ≠ -1 ∧ q ^ 2 = q⁻¹ ∧ q⁻¹ ^ 2 = q := by
  have hq3 : q ^ 3 = 1 := Units.ext (by simpa [Units.val_pow_eq_pow_val] using hq.pow_eq_one)
  have hq1 : q ≠ 1 := fun h ↦ hq.ne_one (by decide) (congrArg Units.val h)
  have hq2 : q ^ 2 ≠ 1 := fun h ↦ by
    have hval : (q : K) ^ 2 = 1 := by
      have := congrArg Units.val h
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using this
    exact hq.pow_ne_one_of_pos_of_lt (by decide : 2 ≠ 0) (by decide : 2 < 3) hval
  have hqm1 : q ≠ -1 := fun h ↦ by
    have h1 : (-1 : Kˣ) ^ 3 = 1 := h ▸ hq3
    have h2 : (-1 : Kˣ) ^ 3 = -1 := by rw [pow_succ, sq]; simp
    exact neg_one_ne_one_units (h2.symm.trans h1)
  have hqsq : q ^ 2 = q⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [pow_succ, sq] using hq3)
  have hqinvsq : q⁻¹ ^ 2 = q := by
    rw [← hqsq, ← pow_mul]
    calc q ^ (2 * 2) = q ^ 3 * q := pow_succ q 3
      _ = 1 * q := by rw [hq3]
      _ = q := one_mul q
  exact ⟨hq3, hq1, hq2, hqm1, hqsq, hqinvsq⟩

private lemma prim3Unit_mul_or_sq {K : Type*} [CommRing K] {N : ℕ} {q : Kˣ} (hq3 : q ^ 3 = 1)
    (s : Fin N → Bool) (a b : Fin N) :
    (-(prim3Unit q s a * prim3Unit q s b)) * (-(prim3Unit q s a)) = 1 ∨
      (-(prim3Unit q s a * prim3Unit q s b)) ^ 2 = 1 := by
  have hqinv3 : q⁻¹ ^ 3 = 1 := by rw [inv_pow, hq3, inv_one]
  cases ha : s a <;> cases hb : s b
  · left
    simp only [prim3Unit, ha, hb, Bool.false_eq_true, ↓reduceIte, neg_mul, mul_neg, neg_neg]
    simpa [pow_succ, sq] using hq3
  · right; simp [prim3Unit, ha, hb]
  · right; simp [prim3Unit, ha, hb]
  · left
    simp only [prim3Unit, ha, hb, ↓reduceIte, neg_mul, mul_neg, neg_neg]
    simpa [pow_succ, sq] using hqinv3

/-- Arithmeticity of cyclotomic $R_3$ Type $B$ generalized Dynkin diagrams
(Heckenberger, *Adv. Math.* **220**, 2009, Table C, Row 6) under standard Lean axioms. -/
theorem isArithmetic_typeB_prim3 {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : 2 ≤ m)
    {q : Kˣ} (hq : IsPrimitiveRoot (q : K) 3) (S : Finset (Fin (m - 1)))
    (D : GeneralizedDynkinDiagram (Fin m) Kˣ)
    (hv_lt : ∀ k : Fin m, (hk : k.val < m - 1) →
      D.vertexLabel k = (simpleChainGDD (m - 1) (-q⁻¹) S).vertexLabel ⟨k.val, hk⟩)
    (hv_last : D.vertexLabel ⟨m - 1, by omega⟩ = q)
    (he_lt : ∀ i j : Fin m, (hi : i.val < m - 1) → (hj : j.val < m - 1) →
      D.edgeLabel i j = (simpleChainGDD (m - 1) (-q⁻¹) S).edgeLabel ⟨i.val, hi⟩ ⟨j.val, hj⟩)
    (he_attach : D.edgeLabel ⟨m - 2, by omega⟩ ⟨m - 1, by omega⟩ = -q)
    (he_other : ∀ i : Fin m, i.val < m - 2 → D.edgeLabel i ⟨m - 1, by omega⟩ = 1) :
    D.IsArithmetic := by
  obtain ⟨hq3, hq1, hq2, hqm1, hqsq, hqinvsq⟩ := prim3_facts hq
  have hqinv1 : q⁻¹ ≠ 1 := inv_ne_one.mpr hq1
  have hnegq : -q ≠ 1 := fun h ↦ hqm1 (by simpa using congrArg Neg.neg h)
  have hnegqinv : -q⁻¹ ≠ 1 := fun h ↦
    hqm1 (by simpa using congrArg Inv.inv (by simpa using congrArg Neg.neg h : q⁻¹ = -1))
  let s : Fin m → Bool := fun a ↦
    if ha : a.val < m - 1 then decide ((⟨a.val, ha⟩ : Fin (m - 1)) ∈ S) else false
  have hu_cube : ∀ a : Fin m, prim3Unit q s a ^ 3 = 1 := fun a ↦ by
    cases ha : s a <;> simp [prim3Unit, ha, hq3, inv_pow]
  have hu_ne : ∀ a : Fin m, prim3Unit q s a ≠ 1 := fun a ↦ by
    cases ha : s a <;> simp [prim3Unit, ha, hq1, hqinv1]
  have hu_sq_ne : ∀ a : Fin m, prim3Unit q s a ^ 2 ≠ 1 := fun a ↦ by
    cases ha : s a <;> simp [prim3Unit, ha, hq2]
  have hu_inv_sq : ∀ a : Fin m, (prim3Unit q s a)⁻¹ * (prim3Unit q s a)⁻¹ = prim3Unit q s a := by
    intro a
    cases ha : s a
    · simp only [prim3Unit, ha, Bool.false_eq_true, ↓reduceIte]
      simpa [sq] using hqinvsq
    · simp only [prim3Unit, ha, ↓reduceIte, inv_inv]
      simpa [sq] using hqsq
  have hneg_u_ne : ∀ a : Fin m, -(prim3Unit q s a) ≠ 1 := fun a ↦ by
    cases ha : s a <;> simp [prim3Unit, ha, hnegq, hnegqinv]
  have hneg_u_sq_ne : ∀ a : Fin m, -(prim3Unit q s a * prim3Unit q s a) ≠ 1 := by
    intro a
    cases ha : s a
    · simp only [prim3Unit, ha, Bool.false_eq_true, ↓reduceIte]
      rw [← sq, hqsq]; exact hnegqinv
    · simp only [prim3Unit, ha, ↓reduceIte]
      rw [← sq, hqinvsq]; exact hnegq
  have hdiag_val : ∀ (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool) (k : Fin m),
      signedDiagBichar (prim3Unit q s) (typeBBasis hm π τ k) (typeBBasis hm π τ k) =
        if hk : k.val + 1 < m then -(prim3Unit q s (π k) * prim3Unit q s (π ⟨k.val + 1, hk⟩))
        else prim3Unit q s (π k) := by
    intro π τ k
    simp only [typeBBasis]
    split_ifs with hk
    · have hne : π k ≠ π ⟨k.val + 1, hk⟩ := fun h ↦ by
        have := congrArg Fin.val (π.injective h); dsimp at this; omega
      exact signedDiagBichar_diff_self (prim3Unit q s) hne (τ k) (τ ⟨k.val + 1, hk⟩)
    · exact signedDiagBichar_single_self (prim3Unit q s) (π k) (τ k)
  have hdiag_ne : ∀ (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool) (i : Fin m),
      signedDiagBichar (prim3Unit q s) (typeBBasis hm π τ i) (typeBBasis hm π τ i) ≠ 1 := by
    intro π τ i
    rw [hdiag_val]
    split_ifs with hi
    · cases ha : s (π i) <;> cases hb : s (π ⟨i.val + 1, hi⟩)
      · simp only [prim3Unit, ha, hb, Bool.false_eq_true, ↓reduceIte]
        rw [← sq, hqsq]; exact hnegqinv
      · simp [prim3Unit, ha, hb]
      · simp [prim3Unit, ha, hb]
      · simp only [prim3Unit, ha, hb, ↓reduceIte]
        rw [← sq, hqinvsq]; exact hnegq
    · exact hu_ne (π i)
  have harith : IsArithmeticBraiding
      (bicharMatrix (signedDiagBichar (prim3Unit q s)) (typeBBasis hm 1 (fun _ ↦ false))) := by
    refine isArithmeticBraiding_typeB_of_edge hm (signedDiagBichar (prim3Unit q s))
      (fun a ↦ -(prim3Unit q s a)) hdiag_ne
      (fun π τ i j h1 ↦ by
        rw [typeBBasis_mutual_adj_succ_signed hm (prim3Unit q s) π τ h1, hu_inv_sq])
      (fun π τ i j hij h1 h2 ↦
        typeBBasis_mutual_disjoint_signed hm (prim3Unit q s) π τ hij h1 h2)
      hneg_u_ne ?_ ?_
    · intro π τ i hi b hb
      dsimp only
      rw [hdiag_val, dite_eq_left hi]
      rcases hb with rfl | rfl
      · exact prim3Unit_mul_or_sq hq3 s (π i) (π ⟨i.val + 1, hi⟩)
      · rw [mul_comm (prim3Unit q s (π i))]
        exact prim3Unit_mul_or_sq hq3 s (π ⟨i.val + 1, hi⟩) (π i)
    · intro π τ i hi
      dsimp only
      rw [hdiag_val, dite_eq_right hi]
      exact ⟨hu_sq_ne (π i), by rw [mul_neg]; exact hneg_u_sq_ne (π i), Or.inl (hu_cube (π i))⟩
  have hmatch :
      ofBraiding (bicharMatrix (signedDiagBichar (prim3Unit q s))
        (typeBBasis hm 1 (fun _ ↦ false))) = D := by
    refine ofBraiding_bichar_eq_of_simpleChain_attach hm (signedDiagBichar (prim3Unit q s))
      hv_lt hv_last he_lt he_attach he_other ?_ ?_ ?_ ?_ ?_
    · intro k hk
      have hk1 : k.val + 1 < m := by omega
      rw [hdiag_val, dite_eq_left hk1, Equiv.Perm.one_apply, Equiv.Perm.one_apply]
      have hs1 : s k = decide ((⟨k.val, hk⟩ : Fin (m - 1)) ∈ S) := by simp [s, hk]
      by_cases hkn : k.val + 1 < m - 1
      · rw [simpleChainGDD_vertexLabel_eq_of_lt hnegqinv S hkn]
        have hs2 : s ⟨k.val + 1, hk1⟩ = decide ((⟨k.val + 1, hkn⟩ : Fin (m - 1)) ∈ S) := by
          simp [s, hkn]
        by_cases h1 : (⟨k.val, hk⟩ : Fin (m - 1)) ∈ S <;>
          by_cases h2 : (⟨k.val + 1, hkn⟩ : Fin (m - 1)) ∈ S
        · simp only [prim3Unit, hs1, hs2, h1, h2, decide_true, ↓reduceIte, iff_self, inv_neg,
            inv_inv]
          rw [← sq, hqinvsq]
        · simp [prim3Unit, hs1, hs2, h1, h2]
        · simp [prim3Unit, hs1, hs2, h1, h2]
        · simp only [prim3Unit, hs1, hs2, h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte,
            iff_self]
          rw [← sq, hqsq]
      · rw [simpleChainGDD_vertexLabel_of_not_lt (-q⁻¹) S hkn]
        have hs2 : s ⟨k.val + 1, hk1⟩ = false := by simp [s, hkn]
        by_cases h1 : (⟨k.val, hk⟩ : Fin (m - 1)) ∈ S
        · simp [prim3Unit, hs1, hs2, h1]
        · simp only [prim3Unit, hs1, hs2, h1, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [← sq, hqsq]
    · rw [hdiag_val, dite_eq_right (by dsimp; omega), Equiv.Perm.one_apply]
      simp [prim3Unit, s]
    · intro i j hj h1
      rw [typeBBasis_mutual_adj_succ_signed hm (prim3Unit q s) 1 (fun _ ↦ false) h1,
        Equiv.Perm.one_apply, hu_inv_sq]
      have hsj : s j = decide ((⟨j.val, hj⟩ : Fin (m - 1)) ∈ S) := by simp [s, hj]
      by_cases hjS : (⟨j.val, hj⟩ : Fin (m - 1)) ∈ S <;>
        simp [prim3Unit, hsj, hjS, inv_neg]
    · rw [typeBBasis_mutual_adj_succ_signed hm (prim3Unit q s) 1 (fun _ ↦ false) (by dsimp; omega),
        Equiv.Perm.one_apply, hu_inv_sq]
      simp [prim3Unit, s]
    · intro i j hij h1 h2
      exact typeBBasis_mutual_disjoint_signed hm (prim3Unit q s) 1 (fun _ ↦ false) hij h1 h2
  exact hmatch ▸ (isArithmetic_ofBraiding_iff _).mpr harith

end SignedDiagBichar

end PaperLib.NicholsAlgebra
